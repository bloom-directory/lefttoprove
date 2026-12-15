# Shared by native verification and the acceptance driver.

embed() {
    od -An -v -tx1 "$1" | awk -v name="$2" '
        BEGIN { printf "Definition %s : list byte := [\n", name }
        {
            for (i = 1; i <= NF; i++) {
                if (seen++) printf "; "
                printf "Byte.x%s", $i
            }
            printf "\n"
        }
        END { print "]." }
    '
}

compile_proof() (
    rocq compile -q "$@" proof/ArtifactBytes.v || exit
    files=$(rocq dep -sort "$@" proof/*.v) || exit
    for file in $files; do
        case $file in
            proof/ArtifactBytes.v) ;;
            proof/*.v) rocq compile -q "$@" "$file" || exit ;;
        esac
    done
)
