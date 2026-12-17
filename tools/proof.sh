#!/bin/sh
# Keep generated proof objects separate for the two board sizes.
set -eu
side=${1:?board side required}
direct=${2:-0}
case "$side" in 13|14) ;; *) exit 2 ;; esac
case "$direct" in 0|8|9|square) ;; *) exit 2 ;; esac
dir=build/coq"$side"
mkdir -p "$dir"
for source in formal/*.v
do
    case "$source" in
        formal/Board.v|formal/Board14.v) continue ;;
    esac
    case "$side:$source" in
        13:formal/FullSquare14.v|14:formal/FullSquare13.v|14:formal/Examples.v) continue ;;
    esac
    cp -p "$source" "$dir/"
done
if [ "$side" = 13 ]
then
    cp -p formal/Board.v "$dir/"
else
    cp -p formal/Board14.v "$dir/Board.v"
fi
cd "$dir"
coqdep ./*.v > dependencies
exec make --no-print-directory -f ../../formal/Check.mk SIDE="$side" DIRECT="$direct" check
