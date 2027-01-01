# Réalisations réelles régulières de cinq graphes minimalement rigides en dimension trois

[Version 3 sur Hexagon](https://hexagonmath.org/2612.05997v3) · [PDF](2612.05997v3.pdf) · [Sources](2612.05997v3.zip) · [English](README.md)

Le maximum de G160 reste 160. La V3 établit des bornes inférieures de 416 pour G448, 1 440 pour G1664, 4 544 pour H11 et 14 848 pour H12. Leur optimalité reste ouverte. [Sources Lean des quatre bornes](https://github.com/cedredany-cyber/spatial-rigidity-v4/tree/56bef502a999693363319f205875028d23b03fd3). Le DOI Zenodo cité ci-dessous concerne les certificats antérieurs.

## Guide historique de la V2


Daniel Kanaan, chercheur indépendant, France — [ORCID](https://orcid.org/0009-0006-5641-1345).

- [Prépublication sur Hexagon (v2)](https://hexagonmath.org/2612.05997v2)
- [Archive de preuves sur Zenodo (version 4)](https://doi.org/10.5281/zenodo.25529634) : notice et DOI publics, accès aux fichiers actuellement restreint.
- [Reproduction en Python et Lean (anglais)](REPRODUCIBILITY.md)

## Résumé

Combien de formes distinctes un graphe rigide peut-il prendre dans l’espace quand on fixe la longueur de chaque arête ? Pour G160, un graphe minimalement rigide à huit sommets, la prépublication établit que le nombre maximal de réalisations réelles régulières est de 160. Trois jeux de longueurs au carré atteignent chacun ce maximum. L’article certifie aussi au moins 384 réalisations pour G448 et au moins 1 280 pour G1664. Chaque décompte porte sur un seul jeu de longueurs et des sommets étiquetés. On identifie les translations et les rotations propres et on compte séparément les images miroir. L’archive de preuves contient des contrôles arithmétiques en Python et une vérification formelle en Lean 4.

**Mots-clés** — théorie de la rigidité, graphes minimalement rigides, réalisations réelles, plongements en dimension trois, géométrie des distances, systèmes de barres et articulations, preuves assistées par ordinateur, Lean 4.

La vérification formelle a des dépendances de calcul explicitées dans l'archive de preuves. [Article et résultats en anglais](README.md)

Le projet a été conçu et dirigé par Daniel Kanaan, notamment à partir de ses recherches antérieures sur les singularités et l'algèbre de Grassmann-Cayley. ChatGPT a contribué substantiellement aux constructions, preuves, calculs, programmes, formalisation et rédaction. Voir l'article pour la déclaration complète.

 Les licences applicables sont celles des notices d'origine et les conditions du service. Les travaux non publiés n'y figurent pas.

## Autres travaux de Daniel Kanaan

[Reconstruction des polytopes convexes](https://hexagonmath.org/2612.08003v1) · [Preuves Lean sur GitHub](https://github.com/cedredany-cyber/winter-polytopes)

[Toutes les prépublications sur Hexagon](https://hexagonmath.org/users/user_a40399c6-9101-4e17-8327-a3421d6d1769)
