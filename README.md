# Conjecture Platon–Pythagore

Dépôt privé de Tomy Verreault. Il porte la conjecture d'unification Platon–Pythagore, son papier et les pièces Lean 4 qui jugent ses équations au noyau.

## La conjecture

Pour tous réels a, b, c liés par la relation de Pythagore a² + b² = c², on forme l'invariant du triplet I(a, b, c) = a² + b² − c² et la somme du Timée S = Σ_{n=0}^{3} (2ⁿ + 3ⁿ), somme des quatre premiers termes des deux séries du Même (1, 2, 4, 8) et de l'Autre (1, 3, 9, 27) par lesquelles Platon, aux sections 35b à 36b du Timée, compose l'âme du monde. La conjecture affirme l'identité :

I(a, b, c) + S = F₁₀,

où F₁₀ = 55 est le dixième nombre de Fibonacci. Sur un triplet pythagoricien, l'invariant s'annule et la somme du Timée vaut (1 + 2 + 4 + 8) + (1 + 3 + 9 + 27) = 15 + 40 = 55.

## Contenu du dépôt

- `PAPIER_CONJECTURE_PLATON_PYTHAGORE_V1.pdf` — le papier : « La conjecture Platon–Pythagore : l'invariant du triplet, la somme du Timée et le dixième nombre de Fibonacci », Tomy Verreault, 26 décembre 2026, 9 pages, MD5 `a2f7abc901939733447d7700e5d5227d`.
- `PlatoPythagorasConjectureProbe_v2.lean` — la pièce de la conjecture : les définitions `pythagorean_triple_invariant`, `timaeus_series`, `timaeus_total_sum` et le théorème `plato_pythagoras_unification_theorem`. MD5 `678c979957bc28974b21887331fff231`.
- `TimaeusCosmologyProbe_v2.lean` — la pièce du Timée : `same_series`, `other_series`, `timaeus_soul_torsion`, `timaeus_soul_total`, et les théorèmes `timaeus_soul_fibonacci_equivalence` et `timaeus_dual_series_decomposition`. MD5 `4ff0aa9b73ca95c93b3dbbfce7018e57`.
- `PythagoreanHarmonicsProbe.lean` — la pièce des harmoniques : `octave_ratio` (2/1), `fifth_ratio` (3/2), `fourth_ratio` (4/3), `tetraktys` (1 + 2 + 3 + 4), `harmonic_gauge_sum`, et les théorèmes `pythagorean_harmonics_gauge_equivalence` (la somme harmonique vaut 29/6) et `gauge_anchor_from_harmonics` (137/12 − (29/6)/2 = 108/12). MD5 `9ec13268ca67ead9abec0fe27730b701`.

## Valider les équations avec Lean 4

Environnement de jugement : Lean v4.7.0, Mathlib à la révision épinglée `a45ae63747140c1b2cbad9d46f518015c047047a`, dans le projet QuasiMath.

1. Copier les trois fichiers `.lean` du dépôt, sous leurs noms exacts, dans le dossier des modules du projet : `E:\lean_navier\work_h2\quasimath-core\lean\QuasiMath\`.
2. Compiler chaque pièce, une à la fois, depuis la racine du projet :

```
cd E:\lean_navier\work_h2\quasimath-core\lean
lake build QuasiMath.PlatoPythagorasConjectureProbe_v2
lake build QuasiMath.TimaeusCosmologyProbe_v2
lake build QuasiMath.PythagoreanHarmonicsProbe
```

3. Le verdict se lit aux blocs d'impression au bas de chaque pièce : chaque `#print` rend l'énoncé de sa déclaration et chaque `#print axioms` rend son bilan d'axiomes. La certitude tient à la forme complète : code de sortie 0, produit `.olean` écrit, bilans d'axiomes sans `sorryAx`. Les bilans des formes v1 et les sièges des réparations v2 sont consignés dans la table de consignation du papier (section 8) ; les bilans imprimés des formes v2 y tiennent en restes nommés R1 et R2, en leurs termes.
