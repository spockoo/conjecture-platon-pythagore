# La conjecture Platon–Pythagore

### L'invariant du triplet, la somme du Timée et le dixième nombre de Fibonacci

**Tomy Verreault** — chercheur indépendant
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--1990--5271-a6ce39?style=flat&logo=orcid&logoColor=white)](https://orcid.org/0009-0007-1990-5271)
ORCID : [0009-0007-1990-5271](https://orcid.org/0009-0007-1990-5271)

---

## La conjecture

Pour tous réels $a$, $b$, $c$ liés par la relation de Pythagore $a^2 + b^2 = c^2$, on forme l'invariant du triplet

$$I(a, b, c) = a^2 + b^2 - c^2$$

et la somme du Timée

$$S = \sum_{n=0}^{3} \left(2^n + 3^n\right),$$

somme des quatre premiers termes des deux séries du Même ($1, 2, 4, 8$) et de l'Autre ($1, 3, 9, 27$) par lesquelles Platon, aux sections 35b à 36b du *Timée*, compose l'âme du monde. La conjecture, énoncée par l'auteur en septembre 2026, affirme l'identité :

$$I(a, b, c) + S = F_{10}$$

où $F_{10} = 55$ est le dixième nombre de Fibonacci. Sur un triplet pythagoricien, l'invariant s'annule, et la somme du Timée vaut $(1 + 2 + 4 + 8) + (1 + 3 + 9 + 27) = 15 + 40 = 55$.

Chaque fait du papier est formalisé en **Lean 4** sur Mathlib et jugé au noyau ; les pièces sources sont déposées au présent dépôt et le papier les consigne pièce par pièce, déclaration par déclaration, en sa table finale.

## Contenu du dépôt

| Fichier | Contenu |
|---|---|
| `PAPIER_CONJECTURE_PLATON_PYTHAGORE_V1.pdf` | Le papier, 9 pages, en sa forme portant l'ORCID de l'auteur. MD5 `f0de5409da51402688b52e5284f13fe8` |
| `PlatoPythagorasConjectureProbe_v2.lean` | La pièce de la conjecture : `pythagorean_triple_invariant`, `timaeus_series`, `timaeus_total_sum`, et le théorème `plato_pythagoras_unification_theorem`. MD5 `678c979957bc28974b21887331fff231` |
| `TimaeusCosmologyProbe_v2.lean` | La pièce du Timée : `same_series`, `other_series`, `timaeus_soul_torsion`, `timaeus_soul_total`, et les théorèmes `timaeus_soul_fibonacci_equivalence` et `timaeus_dual_series_decomposition`. MD5 `4ff0aa9b73ca95c93b3dbbfce7018e57` |
| `PythagoreanHarmonicsProbe.lean` | La pièce des harmoniques : `octave_ratio` (2/1), `fifth_ratio` (3/2), `fourth_ratio` (4/3), `tetraktys` (1 + 2 + 3 + 4), `harmonic_gauge_sum`, et les théorèmes `pythagorean_harmonics_gauge_equivalence` (29/6) et `gauge_anchor_from_harmonics` (137/12 − (29/6)/2 = 108/12). MD5 `9ec13268ca67ead9abec0fe27730b701` |
| `sources/papier.tex` | La source LaTeX du papier |
| `figures/` | Les cinq figures TikZ du papier : le triangle 3–4–5 et ses carrés, le diagramme lambda de Platon, les progressions en barres et la suite de Fibonacci, la tétraktys, la corde vibrante et ses harmoniques |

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

3. Le verdict se lit aux blocs d'impression au bas de chaque pièce : chaque `#print` rend l'énoncé de sa déclaration et chaque `#print axioms` rend son bilan d'axiomes. La certitude tient à la forme complète : code de sortie 0, produit `.olean` écrit, bilans d'axiomes sans `sorryAx`.

## Recompiler le papier

La source du papier siège en `sources/papier.tex` et inclut ses figures depuis le dossier frère `figures/` ; compiler depuis le dossier `sources/` :

```
cd sources
pdflatex papier.tex
pdflatex papier.tex
pdflatex papier.tex
```

## Consignation

Les bilans des formes v1 des pièces et les sièges des réparations v2 sont consignés dans la table de consignation du papier (section 8) ; les bilans imprimés des formes v2 y tiennent en restes nommés R1 et R2, en leurs termes. Aucun bilan n'est porté au présent dépôt au delà de ce que les pièces et le papier portent en leurs formes.
