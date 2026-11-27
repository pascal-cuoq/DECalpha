#!/bin/sh
# Makes x86-64-macOS.S again from x86-64.S, after any edit of
# x86-64.S or to_macOS.ml (see to_macOS.ml). It needs the OCaml
# toplevel, ocaml, which the build doesn't: the result is committed,
# and the Makefile only reads it.
set -e
cd "$(dirname "$0")"
ocaml to_macOS.ml x86-64.S > x86-64-macOS.S.tmp
mv x86-64-macOS.S.tmp x86-64-macOS.S
