#!/bin/sh
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$here/../root
: "${WASMCERT:?Set WASMCERT to the built WasmCert-Rocq checkout}"
wasmcert=$(CDPATH= cd -- "$WASMCERT" && pwd)
theories="$wasmcert/_build/default/theories"
expected=ca398b783ee58063d967891c0e149f6bd51d00ed
if [ "$(git -C "$wasmcert" rev-parse HEAD)" != "$expected" ]; then
    printf 'Expected WasmCert-Rocq revision %s\n' "$expected" >&2
    exit 1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
case $# in
    0)
        wasm-tools parse "$root/root.wat" -o "$work/root.wasm"
        wasm-tools parse "$here/echo.wat" -o "$work/echo.wasm"
        ;;
    2)
        cp "$1" "$work/root.wasm"
        cp "$2" "$work/echo.wasm"
        ;;
    *)
        printf 'Usage: verify.sh [root.wasm echo.wasm]\n' >&2
        exit 2
        ;;
esac
# Compile the shared root proof against the same embedded root bytes.
mkdir "$work/proof" "$work/spec"
cp "$root/Steps.v" "$root/Root.v" "$here/Echo.v" "$work/proof/"
cp "$here/Contract.v" "$work/spec/EchoContract.v"
cp "$root/Contract.v" "$work/spec/RootContract.v"
cd "$work"

embed() {
    od -An -v -tx1 "$1" > bytes.txt
    awk -v name="$2" '
        BEGIN {
            printf "Definition %s : list byte := [\n", name
        }
        {
            for (i = 1; i <= NF; i++) {
                if (seen++) printf "; "
                printf "Byte.x%s", $i
            }
            printf "\n"
        }
        END { print "]." }
    ' bytes.txt
}

{
    printf '%s\n' 'From Stdlib Require Import List Strings.Byte.' 'Import ListNotations.'
    embed root.wasm root_bytes
    embed echo.wasm echo_bytes
} > proof/ArtifactBytes.v

set -- -R "$theories" Wasm -Q spec Specs -Q proof RootIO
rocq compile -q "$@" spec/RootContract.v
rocq compile -q "$@" spec/EchoContract.v
rocq compile -q "$@" proof/ArtifactBytes.v
rocq compile -q "$@" proof/Steps.v
rocq compile -q "$@" proof/Root.v
rocq compile -q "$@" proof/Echo.v
"$here/../../verify" -silent "$@" RootIO.Echo
printf '%s\n' 'root I/O and echo proofs checked.'
