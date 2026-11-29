# A306589: the fifth and sixth terms

The checked theorem in `Full.lean` is `a 5 = 2581 ∧ a 6 = 27438`. Here the length counts signed powers of either 2 or 3, repetitions allowed. The proof covers every smaller positive integer, not just the two proposed values.

A bit at position 65536+i records an actual representation of i. Shifting and taking unions proves coverage below each target. For non-representability use the closed residue orbits of 2 and 3 modulo 10087262640; there is no cutoff on actual exponents. Modulo its divisor 531440 the four-step set misses 2581. For 27438, group the possible residues of the last summand into ten classes, each with a divisor for which the remaining residue is absent after four steps. The minimum then follows from the definition of `sInf`.

Conjecture: Eric Rowland (2019), [OEIS A306589](https://oeis.org/A306589), sequence by Michel Marcus. Proposed Lean statement by Max Guillabert (@max-otc), [PR 59377](https://github.com/lefttosolve2/open-math-agents/pull/59377). Proof developed using Hermes / gpt-6.2-astra. The replay fetches the attributed exact statement rather than redistributing it. No worldwide priority claim.

Run `bash replay.sh` with a Lean 4.33.1 Mathlib environment in LEAN_PATH and lean on PATH. The local single-threaded kernel check passed, with axioms propext, Classical.choice, Quot.sound. This is not a hosted checker or credit claim.
