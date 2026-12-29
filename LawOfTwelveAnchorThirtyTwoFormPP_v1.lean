import Mathlib

/-!
  # Platon–Pythagore, jugement J8 : l'ancre rationnelle 137/32

  Pièce du prochain papier de la conjecture Platon–Pythagore,
  troisième jugement du chapitre de la loi du 12, au périmètre
  préparé de l'addendum d'élargissement du 2026-12-28. Elle porte
  en jugement l'identité rationnelle de la famille de l'ancre
  137/32, en la forme que la Bibliothèque Céleste porte en son
  siège EQ-TOE-003 : (4 + 2/7) − 1/224 = 137/32, la même valeur
  tenant en sa seconde forme 959/224, les deux fractions reliées
  par le facteur 7 : 959 = 137 · 7 et 224 = 32 · 7.

  La pièce porte les deux théorèmes de ℚ du périmètre : l'identité
  en sa forme portée, et l'égalité des deux formes de la valeur,
  137/32 = 959/224, lue en l'autre sens.

  En son espèce, la présente pièce juge l'identité arithmétique
  que EQ-TOE-003 nomme « parfaite » ; les lectures physiques de la
  famille (le rapport α^{-1}/|C_2| de EQ-TOE-003, le Z_SAA de
  EQ-GRV-003, l'ancre faible de EQ-GRV-002) demeurent hypothèses
  nommées et n'entrent en aucun énoncé de la présente pièce. La
  valeur 137/12 comme loi des forces demeure l'hypothèse nommée
  de l'addendum en son reste R-PP-LOI12-ANTECEDENT.
-/

namespace LawOfTwelveAnchorThirtyTwoFormPP

set_option maxHeartbeats 200000 in
/-- L'identité de l'ancre en sa forme portée : (4 + 2/7) − 1/224
vaut 137/32, par calcul rationnel exact. -/
theorem anchor_thirtytwo_identity :
    (4 + 2 / 7 : ℚ) - 1 / 224 = 137 / 32 := by
  norm_num

set_option maxHeartbeats 200000 in
/-- La valeur de l'ancre en sa seconde forme : 137/32 vaut
959/224, les deux fractions reliées par le facteur 7, par calcul
rationnel exact. -/
theorem anchor_thirtytwo_second_form :
    (137 / 32 : ℚ) = 959 / 224 := by
  norm_num

end LawOfTwelveAnchorThirtyTwoFormPP

#check @LawOfTwelveAnchorThirtyTwoFormPP.anchor_thirtytwo_identity
#print axioms LawOfTwelveAnchorThirtyTwoFormPP.anchor_thirtytwo_identity
#check @LawOfTwelveAnchorThirtyTwoFormPP.anchor_thirtytwo_second_form
#print axioms LawOfTwelveAnchorThirtyTwoFormPP.anchor_thirtytwo_second_form
