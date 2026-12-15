# Loaded by ./verify after selecting a target and a native toolchain.

fail() { printf 'verify: %s\n' "$*" >&2; exit 1; }

setting() { awk -v key="$1" '$1 == key { print $2 }' "$repo/.github/verify.conf"; }

repo_path() {
    [[ $1 =~ ^[a-zA-Z0-9_.-]+(/[a-zA-Z0-9_.-]+)*$ &&
        /$1/ != */../* && /$1/ != */./* ]]
}

identifier() { [[ $1 =~ ^[a-zA-Z_][a-zA-Z_0-9]*$ ]]; }

replay_target() (
    local namespace revision expected key name path extra source filename i
    local proof= statement=
    local -a contracts=() artifacts=() wats=() mappings
    namespace=$(setting namespace)
    identifier "$namespace" || fail "invalid namespace in .github/verify.conf"
    expected=$(setting wasmcert_revision)
    WASMCERT=$(CDPATH= cd -- "$WASMCERT" && pwd)
    revision=$(git -C "$WASMCERT" rev-parse HEAD)
    [[ $revision == "$expected" ]] || fail "expected WasmCert-Rocq revision $expected, found $revision"
    [[ -d "$WASMCERT/_build/default/theories" ]] || fail "build WasmCert-Rocq first"

    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    mkdir "$work/proof" "$work/spec"
    while read -r key name path extra || [[ -n $key ]]; do
        case $key in ''|\#*) continue ;; esac
        [[ -z $extra ]] || fail "$target/verify.conf: too many fields for $key"
        case $key in
            proof)
                [[ -z $proof && -z $path ]] && identifier "$name" ||
                    fail "$target/verify.conf: invalid proof"
                proof=$name
                ;;
            statement)
                [[ -z $statement && -z $path && $name =~ ^[a-zA-Z_][a-zA-Z_0-9]*(\.[a-zA-Z_][a-zA-Z_0-9]*)*$ ]] ||
                    fail "$target/verify.conf: invalid statement"
                statement=$name
                ;;
            source)
                [[ -z $path ]] && repo_path "$name" && [[ -d "$repo/$name" ]] ||
                    fail "$target/verify.conf: invalid source directory $name"
                for source in "$repo/$name"/*.v; do
                    [[ -f $source ]] || continue
                    filename=${source##*/}
                    case $filename in Contract.v|ArtifactBytes.v) continue ;; esac
                    identifier "${filename%.v}" || fail "invalid Rocq source name $filename"
                    [[ ! -L $source && ! -e "$work/proof/$filename" ]] ||
                        fail "expected a unique regular proof source for $filename"
                    cp "$source" "$work/proof/$filename"
                done
                ;;
            contract|artifact)
                identifier "$name" && repo_path "$path" ||
                    fail "$target/verify.conf: invalid $key entry"
                if [[ $key == contract ]]; then
                    [[ -f "$repo/$path" && ! -L "$repo/$path" && ! -e "$work/spec/$name.v" ]] ||
                        fail "expected a unique regular contract for $name"
                    cp "$repo/$path" "$work/spec/$name.v"
                    contracts+=("$name")
                else
                    [[ ! -e "$work/$name.artifact" ]] || fail "duplicate artifact $name"
                    touch "$work/$name.artifact"
                    artifacts+=("$name")
                    wats+=("$path")
                fi
                ;;
            *) fail "$target/verify.conf: unknown entry $key" ;;
        esac
    done < "$repo/targets/$target/verify.conf"

    [[ -n $proof && -n $statement && -f "$work/proof/$proof.v" &&
        -n ${contracts[0]:-} && -n ${artifacts[0]:-} ]] ||
        fail "$target/verify.conf: expected a proof, statement, sources, contracts and artifacts"
    if (( $# != 0 && $# != ${#artifacts[@]} )); then
        printf 'Usage: ./verify %s [' "$target" >&2
        for i in "${!wats[@]}"; do
            (( i == 0 )) || printf ' ' >&2
            filename=${wats[i]##*/}
            printf '%s.wasm' "${filename%.wat}" >&2
        done
        printf ']\n' >&2
        exit 2
    fi

    {
        printf '%s\n' 'From Stdlib Require Import List Strings.Byte.' 'Import ListNotations.'
        for i in "${!artifacts[@]}"; do
            name=${artifacts[i]}
            if (( $# )); then
                cp -- "$1" "$work/$name.wasm"
                shift
            else
                [[ -f "$repo/${wats[i]}" && ! -L "$repo/${wats[i]}" ]] ||
                    fail "expected a regular WAT file at ${wats[i]}"
                wasm-tools parse "$repo/${wats[i]}" -o "$work/$name.wasm"
            fi
            embed "$work/$name.wasm" "$name"
        done
    } > "$work/proof/ArtifactBytes.v"

    mappings=(-R "$WASMCERT/_build/default/theories" Wasm -Q spec Specs -Q proof "$namespace")
    (
        cd "$work"
        for name in "${contracts[@]}"; do
            rocq compile -q "${mappings[@]}" "spec/$name.v"
        done
        compile_proof "${mappings[@]}"
        check_library -silent "${mappings[@]}" "$namespace.$proof"
    )
    printf '%s proof checked.\n' "$target"
)
