import Mathlib

/-!
  # Platon–Pythagore, jugement J7 : le produit télescopique des superparticuliers

  Pièce du prochain papier de la conjecture Platon–Pythagore, deuxième
  jugement du chapitre de la loi du 12, au périmètre préparé de
  l'addendum d'élargissement du 2026-12-28. Elle porte en jugement le
  mécanisme propre du chapitre : le nombre 12 lui-même, comme produit
  exact de la famille des rapports superparticuliers (n + 1)/n, la
  famille harmonique qui porte la somme H = 29/6 en ses trois premiers
  rapports. Le produit des onze premiers rapports, de n = 1 à n = 11,
  vaut exactement 12, par télescopage : chaque numérateur se referme
  sur le dénominateur suivant, et il demeure le dernier numérateur,
  12, sur le premier dénominateur, 1.

  La pièce porte la forme générale télescopique sur `Finset.range` :
  le produit des m premiers rapports vaut m + 1, en tout rang m, par
  induction ; son cas aux onze facteurs, qui vaut 12 ; le produit en
  sa forme littérale des onze facteurs écrits ; et le fait compagnon
  de somme : la somme des mêmes onze rapports vaut 388631/27720, en
  sa fraction exacte revérifiée au calcul à l'addendum.

  En son espèce, la présente pièce juge des identités finies de la
  famille superparticulière en ℚ ; elle ne porte pas sur la valeur
  137/12 comme loi des forces, qui demeure l'hypothèse nommée de
  l'addendum en son reste R-PP-LOI12-ANTECEDENT.
-/

namespace SuperparticularProductTwelveFormPP

set_option maxHeartbeats 200000 in
/-- Le rapport superparticulaire au rang k : (k + 2)/(k + 1) en ℚ,
le rapport (n + 1)/n au rang n = k + 1 de la famille harmonique. -/
def superparticularTerm (k : ℕ) : ℚ := ((k : ℚ) + 2) / ((k : ℚ) + 1)

set_option maxHeartbeats 400000 in
/-- La forme générale télescopique : le produit des m premiers
rapports superparticuliers vaut m + 1, en tout rang m, par
induction sur le rang. -/
theorem superparticular_prod_telescope (m : ℕ) :
    Finset.prod (Finset.range m) superparticularTerm = (m : ℚ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    unfold superparticularTerm
    field_simp
    ring

set_option maxHeartbeats 200000 in
/-- Le cas aux onze facteurs : le produit des onze premiers rapports
superparticuliers vaut exactement 12, par la forme générale au
rang 11. -/
theorem superparticular_prod_eleven :
    Finset.prod (Finset.range 11) superparticularTerm = 12 := by
  rw [superparticular_prod_telescope]
  norm_num

set_option maxHeartbeats 200000 in
/-- Le produit en sa forme littérale : les onze rapports écrits,
(2/1) · (3/2) · (4/3) · (5/4) · (6/5) · (7/6) · (8/7) · (9/8) ·
(10/9) · (11/10) · (12/11), valent exactement 12, par calcul
rationnel exact. -/
theorem superparticular_prod_literal :
    (2 / 1 : ℚ) * (3 / 2) * (4 / 3) * (5 / 4) * (6 / 5) * (7 / 6) *
      (8 / 7) * (9 / 8) * (10 / 9) * (11 / 10) * (12 / 11) = 12 := by
  norm_num

set_option maxHeartbeats 400000 in
/-- Le fait compagnon de somme : la somme des onze premiers rapports
superparticuliers vaut 388631/27720, en sa fraction exacte, par
calcul fini sur la somme dépliée. -/
theorem superparticular_sum_eleven :
    Finset.sum (Finset.range 11) superparticularTerm = 388631 / 27720 := by
  norm_num [Finset.sum_range_succ, superparticularTerm]

end SuperparticularProductTwelveFormPP

#check @SuperparticularProductTwelveFormPP.superparticularTerm
#print axioms SuperparticularProductTwelveFormPP.superparticularTerm
#check @SuperparticularProductTwelveFormPP.superparticular_prod_telescope
#print axioms SuperparticularProductTwelveFormPP.superparticular_prod_telescope
#check @SuperparticularProductTwelveFormPP.superparticular_prod_eleven
#print axioms SuperparticularProductTwelveFormPP.superparticular_prod_eleven
#check @SuperparticularProductTwelveFormPP.superparticular_prod_literal
#print axioms SuperparticularProductTwelveFormPP.superparticular_prod_literal
#check @SuperparticularProductTwelveFormPP.superparticular_sum_eleven
#print axioms SuperparticularProductTwelveFormPP.superparticular_sum_eleven
