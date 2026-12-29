# Sets of small degree in grids, leaper graphs and hypercubes

This repository holds two papers by Balazs Pejo with their programs and Lean files. Both ask how large a set of vertices of a graph can be if every vertex of the set has only a few neighbours in the set. The papers cite each other, and each one can be read on its own.

| Folder | Paper | Subject |
|---|---|---|
| `densities` | `densities/ct90-densities.pdf`, "The density of sets of maximum degree two in grids and in leaper graphs" | at most two neighbours: the grids of dimension three and four, the knight, and the chess pieces that generalize it |
| `hypercube` | `hypercube/ct90-hypercube.pdf`, "Low-degree sets slightly larger than half of the hypercube" | how far beyond half of the N-dimensional hypercube a set of given maximum degree can go, and what this says about Boolean functions of low sensitivity |

Each folder has its own `README.md`, which lists the command, the expected output and the run time for every computed statement of its paper, and a folder `lean` with the Lean 4 formalization of part of the results. Run the commands of a paper from its folder. No program of one folder uses a file of the other.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The papers are not covered by it.
