# Requires Coq 8.18 (tested); no external libraries.
FILES = Core Tree Nec Outcome Basics Main Gadget Ltl Common Monitor Safety Summary
all:
	for f in $(FILES); do coqc -q -Q . "" $$f.v || exit 1; done
clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux .lia.cache
