# Lean checks

`Basic.lean` is checked with Lean 4.12 and the bundled `Std.Tactic` library.
It proves the natural-number identities used in the lowest-common-ancestor
counting argument.

The paper's remaining facts involve Gaussian measures, Radon--Nikodym
 derivatives, maximal inequalities, and Paley--Zygmund. The repository does not
contain a measure-theory or probability library, so those analytic statements
are not represented as Lean theorems here. Adding axioms for them would make a
file compile while failing to provide the requested formal proof. The paper
therefore states those ingredients and proves the finite algebra around them,
without claiming a complete Lean formalization.
