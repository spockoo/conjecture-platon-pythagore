import Mathlib

/-!
  # Platon–Pythagore, jugement J6 : les décompositions rationnelles de 137/12

  Pièce du prochain papier de la conjecture Platon–Pythagore, premier
  jugement du chapitre de la loi du 12, au périmètre préparé de
  l'addendum d'élargissement du 2026-12-28. Elle porte en jugement les
  trois identités rationnelles de la valeur 137/12, revérifiées au
  calcul exact des fractions à l'addendum : la décomposition en part
  entière et reste, 137/12 = 11 + 5/12 ; la différence à la somme
  harmonique jugée H = 29/6, 137/12 − 29/6 = 79/12 ; et le lien
  rationnel exact entre la valeur de la loi, H et le nombre 55 du
  papier, 137/12 = 29/6 + 55/12 + 2.

  En son espèce, la présente pièce juge des identités de la valeur en
  ℚ ; elle ne juge pas que la loi des forces vaut cette valeur, qui
  demeure l'hypothèse nommée de l'addendum (sa somme des forces, ses
  termes indéfinis en aucun siège lu), en son reste
  R-PP-LOI12-ANTECEDENT. L'ancrage conditionnel de la valeur tient
  jugé en son objet du premier papier ; les présentes décompositions
  sont la matière finie jugeable de la valeur, en ses trois formes.
-/

namespace LawOfTwelveDecompositionsFormPP

set_option maxHeartbeats 200000 in
/-- La décomposition de la valeur en part entière et reste : 137/12
vaut 11 + 5/12, par calcul rationnel exact. -/
theorem lawOfTwelve_eq_eleven_add_five_twelfths :
    (137 / 12 : ℚ) = 11 + 5 / 12 := by
  norm_num

set_option maxHeartbeats 200000 in
/-- La différence de la valeur à la somme harmonique : 137/12 − 29/6
vaut 79/12, la somme harmonique H reprise en sa valeur jugée 29/6 du
premier papier, par calcul rationnel exact. -/
theorem lawOfTwelve_sub_harmonic :
    (137 / 12 : ℚ) - 29 / 6 = 79 / 12 := by
  norm_num

set_option maxHeartbeats 200000 in
/-- Le lien rationnel exact : 137/12 vaut 29/6 + 55/12 + 2, la valeur
de la loi décomposée en la somme harmonique jugée, le nombre 55 du
papier en son douzième, et l'entier 2, par calcul rationnel exact. -/
theorem lawOfTwelve_eq_harmonic_add :
    (137 / 12 : ℚ) = 29 / 6 + 55 / 12 + 2 := by
  norm_num

end LawOfTwelveDecompositionsFormPP

#check @LawOfTwelveDecompositionsFormPP.lawOfTwelve_eq_eleven_add_five_twelfths
#print axioms LawOfTwelveDecompositionsFormPP.lawOfTwelve_eq_eleven_add_five_twelfths
#check @LawOfTwelveDecompositionsFormPP.lawOfTwelve_sub_harmonic
#print axioms LawOfTwelveDecompositionsFormPP.lawOfTwelve_sub_harmonic
#check @LawOfTwelveDecompositionsFormPP.lawOfTwelve_eq_harmonic_add
#print axioms LawOfTwelveDecompositionsFormPP.lawOfTwelve_eq_harmonic_add
