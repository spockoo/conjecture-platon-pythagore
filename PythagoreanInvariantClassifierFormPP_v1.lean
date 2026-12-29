import Mathlib

/-
Piece : l'invariant pythagoricien comme classifieur.
Pour tous reels a, b, c, l'invariant
I(a, b, c) = a^2 + b^2 - c^2, porte en copie
gouvernee de l'objet juge
pythagorean_triple_invariant de la piece
PlatoPythagorasConjectureProbe_v2 (le premier
papier de la conjecture, en sa forme signee v2).
Jugement J3 de la route du prochain papier de la
conjecture Platon-Pythagore, au perimetre prepare
du dossier de conception du 2026-12-28 : le pas
d'annulation du papier V1 (son pas E2) promu en
declaration propre, l'exemple gouvernant
I(3, 4, 5) = 0 en declaration propre (son calcul
E3 promu), et la classification du signe en ses
deux sens : l'invariant est strictement positif
si et seulement si a^2 + b^2 > c^2, et
strictement negatif si et seulement si
a^2 + b^2 < c^2. Le papier y gagne l'invariant
comme instrument de tri des triplets, non comme
seul defaut d'une identite.
Jamais compilee nulle part : son lake build chez
Tomy en sera le premier jugement.
-/

namespace PythagoreanInvariantClassifierFormPP

/-- L'invariant pythagoricien I(a, b, c) = a² + b² − c², en copie
gouvernée de l'objet jugé `pythagorean_triple_invariant` de la pièce
de la conjecture en sa forme v2. -/
def pythInvariant (a b c : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 - c ^ 2

set_option maxHeartbeats 200000 in
/-- L'annulation de l'invariant, en déclaration propre : sur un triplet
pythagoricien, l'invariant vaut zéro. C'est le pas E2 du papier publié,
promu en son objet. -/
theorem pythInvariant_eq_zero_of_pythagorean (a b c : ℝ)
    (h : a ^ 2 + b ^ 2 = c ^ 2) : pythInvariant a b c = 0 := by
  unfold pythInvariant
  linarith

set_option maxHeartbeats 200000 in
/-- L'exemple gouvernant en déclaration propre : I(3, 4, 5) = 0, par
9 + 16 − 25 = 0. C'est le calcul E3 du papier publié, promu en son
objet. -/
theorem pythInvariant_three_four_five : pythInvariant 3 4 5 = 0 := by
  unfold pythInvariant
  norm_num

set_option maxHeartbeats 200000 in
/-- La classification du signe, sens positif : l'invariant est
strictement positif si et seulement si a² + b² > c², pour tous réels
a, b, c. L'invariant est la différence même des deux membres, et le
signe de la différence statue. -/
theorem pythInvariant_pos_iff (a b c : ℝ) :
    0 < pythInvariant a b c ↔ c ^ 2 < a ^ 2 + b ^ 2 := by
  unfold pythInvariant
  constructor
  · intro h
    linarith
  · intro h
    linarith

set_option maxHeartbeats 200000 in
/-- La classification du signe, sens négatif : l'invariant est
strictement négatif si et seulement si a² + b² < c², pour tous réels
a, b, c. -/
theorem pythInvariant_neg_iff (a b c : ℝ) :
    pythInvariant a b c < 0 ↔ a ^ 2 + b ^ 2 < c ^ 2 := by
  unfold pythInvariant
  constructor
  · intro h
    linarith
  · intro h
    linarith

end PythagoreanInvariantClassifierFormPP

#check @PythagoreanInvariantClassifierFormPP.pythInvariant
#print axioms PythagoreanInvariantClassifierFormPP.pythInvariant
#check @PythagoreanInvariantClassifierFormPP.pythInvariant_eq_zero_of_pythagorean
#print axioms PythagoreanInvariantClassifierFormPP.pythInvariant_eq_zero_of_pythagorean
#check @PythagoreanInvariantClassifierFormPP.pythInvariant_three_four_five
#print axioms PythagoreanInvariantClassifierFormPP.pythInvariant_three_four_five
#check @PythagoreanInvariantClassifierFormPP.pythInvariant_pos_iff
#print axioms PythagoreanInvariantClassifierFormPP.pythInvariant_pos_iff
#check @PythagoreanInvariantClassifierFormPP.pythInvariant_neg_iff
#print axioms PythagoreanInvariantClassifierFormPP.pythInvariant_neg_iff
