// Verifies the certificates of Proposition 7.2 (window side 4) and of Remark 7.3 (window side 3).
//
// usage: verify_means 4 certificate [a b d]
//
//	verify_means 3 certificate [a b d]
//
// With the arguments a b d the integer d is added to the value of the entry "g a b" after reading; this is the control.
// The format of the certificates, with the order of the bits, is described in the README of the package. All decisions are made in 64 bit
// integers, after multiplication by 648 D for side 4, where D is the common denominator.
//
// Side 3: all pseudosnakes of {0,1,2}^3 are listed layer by layer and the inequality is tested for each.
//
// Side 4: Phi is the mean of the 12 values chi of the 3x3x4 boxes. If Phi(S) >= bound, then up to symmetry the four boxes along the z-axis
// have a mean of at least the bound, and so has one of the two pairs of them that fill a 3x4x4 slab. The program lists the boxes that can
// occur in such a slab, joins them to slabs, adds every set of cells in the fourth layer, and computes Phi from its definition for the sets
// that remain.
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

var D, num, den int64
var G [512 * 512]int64
var F []int64 // 4096*4096

func perm(m int, p []int) int {
	r := 0
	for i, j := range p {
		if m>>i&1 == 1 {
			r |= 1 << j
		}
	}
	return r
}

func load(fn string, da, db int, dn int64) {
	h, err := os.Open(fn)
	if err != nil {
		panic(err)
	}
	sc := bufio.NewScanner(h)
	sc.Scan()
	if c, _ := fmt.Sscan(sc.Text(), &D, &num, &den); c != 3 || D <= 0 || den <= 0 {
		panic("malformed first line of the certificate")
	}
	var s9, s12 [][]int
	for t := 0; t < 2; t++ {
		for u := 0; u < 2; u++ {
			for w := 0; w < 2; w++ {
				p := make([]int, 9)
				for i := 0; i < 3; i++ {
					for j := 0; j < 3; j++ {
						a, b := i, j
						if u == 1 {
							a = 2 - a
						}
						if w == 1 {
							b = 2 - b
						}
						if t == 1 {
							a, b = b, a
						}
						p[3*i+j] = 3*a + b
					}
				}
				s9 = append(s9, p)
			}
		}
	}
	for u := 0; u < 2; u++ {
		for w := 0; w < 2; w++ {
			p := make([]int, 12)
			for i := 0; i < 3; i++ {
				for j := 0; j < 4; j++ {
					a, b := i, j
					if u == 1 {
						a = 2 - a
					}
					if w == 1 {
						b = 3 - b
					}
					p[3*j+i] = 3*b + a
				}
			}
			s12 = append(s12, p)
		}
	}
	F = make([]int64, 4096*4096)
	setG := map[int]bool{}
	setF := map[int]bool{}
	ng, nf := 0, 0
	for sc.Scan() {
		t := strings.Fields(sc.Text())
		if len(t) == 0 {
			continue
		}
		if len(t) != 4 || (t[0] != "g" && t[0] != "f") {
			panic("malformed line in the certificate")
		}
		a, e1 := strconv.Atoi(t[1])
		b, e2 := strconv.Atoi(t[2])
		v, e3 := strconv.ParseInt(t[3], 10, 64)
		if e1 != nil || e2 != nil || e3 != nil || a < 0 || b < 0 || (t[0] == "g" && (a > 511 || b > 511)) || a > 4095 || b > 4095 {
			panic("malformed line in the certificate")
		}
		if t[0] == "g" {
			if dn != 0 && a == da && b == db {
				v += dn
				fmt.Println("control: the value of the entry g", a, b, "is changed by", dn, "/ D")
			}
			ng++
			for _, p := range s9 {
				x, y := perm(a, p), perm(b, p)
				if (setG[x*512+y] && G[x*512+y] != v) || (setG[y*512+x] && G[y*512+x] != -v) {
					panic("g inconsistent")
				}
				G[x*512+y], G[y*512+x] = v, -v
				setG[x*512+y], setG[y*512+x] = true, true
				if G[x*512+y] != v {
					panic("g antisymmetry")
				}
			}
		} else {
			nf++
			for _, p := range s12 {
				k := perm(a, p)*4096 + perm(b, p)
				if setF[k] && F[k] != v {
					panic("f inconsistent")
				}
				F[k] = v
				setF[k] = true
			}
		}
	}
	fmt.Println("certificate: D =", D, "bound", num, "/", den, "values of g:", ng, "values of f:", nf)
}

// ---------- layer tools: a 3x3 layer has bit x+3y ----------
var adj9 [9]int
var row, col [3][512]int // row[y][L]: bits x ; col[x][L]: bits y

func initLayers() {
	for y := 0; y < 3; y++ {
		for x := 0; x < 3; x++ {
			m := 0
			for y2 := 0; y2 < 3; y2++ {
				for x2 := 0; x2 < 3; x2++ {
					d := (x-x2)*(x-x2) + (y-y2)*(y-y2)
					if d == 1 {
						m |= 1 << (x2 + 3*y2)
					}
				}
			}
			adj9[x+3*y] = m
		}
	}
	for L := 0; L < 512; L++ {
		for i := 0; i < 3; i++ {
			row[i][L] = L >> (3 * i) & 7
			col[i][L] = (L >> i & 1) | (L>>(i+3)&1)<<1 | (L>>(i+6)&1)<<2
		}
	}
}

// degrees of the layer L are <=2 when the layers U and W (0 if absent) are its neighbours
func okLayer(L, U, W int) bool {
	for v := 0; v < 9; v++ {
		if L>>v&1 == 1 && bits.OnesCount(uint(L&adj9[v]))+(U>>v&1)+(W>>v&1) > 2 {
			return false
		}
	}
	return true
}

// s = D|c| - 27 sum over faces G(face, middle)
func sc3(a, b, c int) int64 {
	s := D * int64(bits.OnesCount(uint(a))+bits.OnesCount(uint(b))+bits.OnesCount(uint(c)))
	t := G[a*512+b] + G[c*512+b]
	x0 := col[0][a] | col[0][b]<<3 | col[0][c]<<6
	x1 := col[1][a] | col[1][b]<<3 | col[1][c]<<6
	x2 := col[2][a] | col[2][b]<<3 | col[2][c]<<6
	y0 := row[0][a] | row[0][b]<<3 | row[0][c]<<6
	y1 := row[1][a] | row[1][b]<<3 | row[1][c]<<6
	y2 := row[2][a] | row[2][b]<<3 | row[2][c]<<6
	t += G[x0*512+x1] + G[x2*512+x1] + G[y0*512+y1] + G[y2*512+y1]
	return s - 27*t
}

// blocks of the z-box with corner outermost in x and y: sum of f(A,B)-f(B,C) for t=x and t=y
func hBox(a, b, c, d int) int64 {
	r := int64(0)
	x0 := col[0][a] | col[0][b]<<3 | col[0][c]<<6 | col[0][d]<<9
	x1 := col[1][a] | col[1][b]<<3 | col[1][c]<<6 | col[1][d]<<9
	x2 := col[2][a] | col[2][b]<<3 | col[2][c]<<6 | col[2][d]<<9
	y0 := row[0][a] | row[0][b]<<3 | row[0][c]<<6 | row[0][d]<<9
	y1 := row[1][a] | row[1][b]<<3 | row[1][c]<<6 | row[1][d]<<9
	y2 := row[2][a] | row[2][b]<<3 | row[2][c]<<6 | row[2][d]<<9
	r = F[x0*4096+x1] - F[x1*4096+x2] + F[y0*4096+y1] - F[y1*4096+y2]
	return r
}

// ---------- window 4x4x4: bit x+4y+16z ----------
func bit(p [3]int) uint64 { return 1 << uint(p[0]+4*p[1]+16*p[2]) }

func layerBits(w uint64, t, h int, o1, n1, o2, n2 int, ax1, ax2 int) int {
	r := 0
	for j := 0; j < n2; j++ {
		for i := 0; i < n1; i++ {
			var p [3]int
			p[t], p[ax1], p[ax2] = h, o1+i, o2+j
			if w&bit(p) != 0 {
				r |= 1 << (i + n1*j)
			}
		}
	}
	return r
}

// 648 D Phi from the definition of Phi
func fullV(w uint64) int64 {
	var tot int64
	for cx := 0; cx < 2; cx++ {
		for cy := 0; cy < 2; cy++ {
			for cz := 0; cz < 2; cz++ {
				c := [3]int{cx, cy, cz}
				n := 0
				for i := 0; i < 27; i++ {
					if w&bit([3]int{cx + i%3, cy + i/3%3, cz + i/9}) != 0 {
						n++
					}
				}
				var gs int64
				for t := 0; t < 3; t++ {
					u, v := (t+1)%3, (t+2)%3
					l0 := layerBits(w, t, c[t], c[u], 3, c[v], 3, u, v)
					l1 := layerBits(w, t, c[t]+1, c[u], 3, c[v], 3, u, v)
					l2 := layerBits(w, t, c[t]+2, c[u], 3, c[v], 3, u, v)
					gs += G[l0*512+l1] + G[l2*512+l1]
				}
				tot += 3 * (D*int64(n) - 27*gs)
			}
		}
	}
	for t := 0; t < 3; t++ {
		for side := 0; side < 2; side++ {
			h := [3]int{0, 1, 2}
			if side == 1 {
				h = [3]int{3, 2, 1}
			}
			for q := 0; q < 2; q++ { // which other axis has length 3
				u, v := (t+1)%3, (t+2)%3
				if q == 1 {
					u, v = v, u
				}
				for o := 0; o < 2; o++ {
					A := layerBits(w, t, h[0], o, 3, 0, 4, u, v)
					B := layerBits(w, t, h[1], o, 3, 0, 4, u, v)
					C := layerBits(w, t, h[2], o, 3, 0, 4, u, v)
					tot -= 648 * (F[A*4096+B] - F[B*4096+C])
				}
			}
		}
	}
	return tot
}

const X0 = 0x1111111111111111
const X3 = 0x8888888888888888
const Y0 = 0x000F000F000F000F
const Y3 = 0xF000F000F000F000

func deg2(w uint64) bool {
	a := (w &^ X3) << 1
	b := (w &^ X0) >> 1
	c := (w &^ Y3) << 4
	d := (w &^ Y0) >> 4
	e := w << 16
	f := w >> 16
	s1, c1 := a^b^c, a&b|a&c|b&c
	s2, c2 := d^e^f, d&e|d&f|e&f
	one := s1 ^ s2
	c3 := s1 & s2
	two := c1 ^ c2 ^ c3
	four := c1&c2 | c1&c3 | c2&c3
	return w&(four|two&one) == 0
}
func slowDeg2(w uint64) bool {
	for i := 0; i < 64; i++ {
		if w>>i&1 == 0 {
			continue
		}
		n := 0
		for j := 0; j < 64; j++ {
			if w>>j&1 == 1 {
				dx, dy, dz := i%4-j%4, i/4%4-j/4%4, i/16-j/16
				if dx*dx+dy*dy+dz*dz == 1 {
					n++
				}
			}
		}
		if n > 2 {
			return false
		}
	}
	return true
}
func reflX(w uint64) uint64 {
	return (w&X0)<<3 | (w&(X0<<1))<<1 | (w&(X0<<2))>>1 | (w&X3)>>3
}
func reflY(w uint64) uint64 {
	return (w&Y0)<<12 | (w&(Y0<<4))<<4 | (w&(Y0<<8))>>4 | (w&Y3)>>12
}
func put(L, z int) uint64 { // 3x3 layer to window corner
	return uint64(L&7|(L>>3&7)<<4|(L>>6&7)<<8) << uint(16*z)
}

type rec struct {
	w uint64
	y int64
}
type lay struct {
	L int
	s int64
}

type pairT struct {
	b, c   int
	lo, hi []lay // layers below b; layers above c
}

func pairs() []pairT {
	var P []pairT
	var one []int
	for L := 0; L < 512; L++ {
		if okLayer(L, 0, 0) {
			one = append(one, L)
		}
	}
	for _, b := range one {
		for _, c := range one {
			if !okLayer(b, c, 0) || !okLayer(c, b, 0) {
				continue
			}
			p := pairT{b: b, c: c}
			for _, a := range one {
				if okLayer(a, b, 0) && okLayer(b, a, c) {
					p.lo = append(p.lo, lay{a, sc3(a, b, c)})
				}
				if okLayer(a, c, 0) && okLayer(c, b, a) {
					p.hi = append(p.hi, lay{a, sc3(a, c, b)})
				}
			}
			sort.Slice(p.lo, func(i, j int) bool { return p.lo[i].s > p.lo[j].s })
			sort.Slice(p.hi, func(i, j int) bool { return p.hi[i].s > p.hi[j].s })
			P = append(P, p)
		}
	}
	return P
}

func boxes(P []pairT, thr, slack int64, keep bool) (int64, []rec) {
	best := int64(-1 << 62)
	var R []rec
	for i := range P {
		p := &P[i]
		for _, l := range p.lo {
			for _, h := range p.hi {
				if l.s+h.s+slack < thr {
					break
				}
				y := l.s + h.s - 648*hBox(l.L, p.b, p.c, h.L)
				if y > best {
					best = y
				}
				if keep && y >= thr {
					R = append(R, rec{put(l.L, 0) | put(p.b, 1) | put(p.c, 2) | put(h.L, 3), y})
				}
			}
		}
	}
	return best, R
}

// join: all u|refl(v), u and v in R, that agree on the overlap, have degree <=2 and y sum >= thr
func join(R []rec, refl func(uint64) uint64, ov uint64, thr int64) []rec {
	Q := make([]rec, len(R))
	for i, r := range R {
		Q[i] = rec{refl(r.w), r.y}
	}
	sort.Slice(Q, func(i, j int) bool {
		a, b := Q[i].w&ov, Q[j].w&ov
		if a != b {
			return a < b
		}
		return Q[i].y > Q[j].y
	})
	idx := map[uint64]int{}
	for i := len(Q) - 1; i >= 0; i-- {
		idx[Q[i].w&ov] = i
	}
	var O []rec
	for _, r := range R {
		k := r.w & ov
		i, ok := idx[k]
		if !ok {
			continue
		}
		for ; i < len(Q) && Q[i].w&ov == k && Q[i].y+r.y >= thr; i++ {
			w := r.w | Q[i].w
			if deg2(w) {
				O = append(O, rec{w, r.y + Q[i].y})
			}
		}
	}
	return O
}

// extend: every slab (x = 0,1,2) by every set of cells in the layer x = 3; keep degree <=2 and
// sum of the four z-box values >= thr
func extend(S []rec, thr int64) []rec {
	var O []rec
	var tried int64
	for _, r := range S {
		// cells of x=3 whose neighbour at x=2 already has two neighbours are excluded
		free := uint64(0)
		for i := uint(3); i < 64; i += 4 {
			if deg2(r.w | 1<<i) {
				free |= 1 << i
			} // a cell alone violating the bound violates it in every larger set
		}
		sub := free
		for {
			tried++
			w := r.w | sub
			if deg2(w) {
				v := reflX(w)
				y := r.y + boxOf(v) + boxOf(reflY(v))
				if y >= thr {
					O = append(O, rec{w, y})
				}
			}
			if sub == 0 {
				break
			}
			sub = (sub - 1) & free
		}
	}
	fmt.Println("sets of cells tried in the fourth layer:", tried)
	return O
}

func main() {
	var da, db int
	var dn int64
	if len(os.Args) == 6 {
		fmt.Sscan(os.Args[3], &da)
		fmt.Sscan(os.Args[4], &db)
		fmt.Sscan(os.Args[5], &dn)
	}
	load(os.Args[2], da, db, dn)
	initLayers()
	P := pairs()
	var cubes, nbox int64
	bestS := int64(-1 << 62)
	for i := range P {
		cubes += int64(len(P[i].lo))
		nbox += int64(len(P[i].lo)) * int64(len(P[i].hi))
		if len(P[i].lo) > 0 && P[i].lo[0].s > bestS {
			bestS = P[i].lo[0].s
		}
	}
	fmt.Println("pseudosnakes of a 3x3x2 box:", len(P), "of a 3x3x3 box:", cubes, "of a 3x3x4 box:", nbox)
	if os.Args[1] == "3" {
		// s/(27 D) <= num/den means s*den <= 27*D*num
		c, over := 0, 0
		for i := range P {
			for _, l := range P[i].lo {
				if l.s*den == 27*D*num {
					c++
				}
				if l.s*den > 27*D*num {
					over++
				}
			}
		}
		fmt.Println("largest value of 27 D den (value - bound):", bestS*den-27*D*num, "sets above the bound:", over, "sets with equality:", c)
		finish(over == 0)
	}
	T := 648 * num / den * D // 648 D times the bound; T/12 for each box
	if 648*num%den != 0 || T%12 != 0 {
		panic("target not integral")
	}
	var mf int64
	for _, v := range F {
		if v > mf {
			mf = v
		}
		if -v > mf {
			mf = -v
		}
	}
	slack := 648 * 4 * mf
	tb := T / 12
	// self test of the pieces: random windows, fullV against the sum of the 12 box values
	selfTest()
	ymax, _ := boxes(P, tb, slack, false)
	fmt.Println("largest value of 54 D (chi - bound):", ymax-tb)
	const ovY = Y0<<4 | Y0<<8
	_, B := boxes(P, 2*tb-ymax, slack, true)
	fmt.Println("pseudosnakes of a box that can occur in such a slab:", len(B))
	S := join(B, reflY, ovY, 2*tb)
	fmt.Println("pseudosnakes of a slab with a mean of at least the bound:", len(S))
	B = nil
	W := extend(S, 4*tb)
	fmt.Println("pseudosnakes of the window whose four boxes have a mean of at least the bound:", len(W))
	best := int64(-1 << 62)
	eq := map[uint64]bool{}
	over := 0
	for _, r := range W {
		if !slowDeg2(r.w) {
			panic("degree")
		}
		v := fullV(r.w)
		if v > best {
			best = v
		}
		if v > T {
			over++
		}
		if v == T {
			eq[r.w] = true
		}
	}
	// orbits of the tight windows under the 48 symmetries
	orb := map[uint64]bool{}
	allw := map[uint64]bool{}
	for w := range eq {
		m := ^uint64(0)
		for _, x := range images(w) {
			if x < m {
				m = x
			}
			allw[x] = true
		}
		orb[m] = true
	}
	fmt.Println("largest value of 648 D (Phi(S) - bound) among them:", best-T, "sets with Phi(S) > bound:", over, "with Phi(S) = bound:", len(eq))
	fmt.Println("with their images under the 48 symmetries, sets with Phi(S) = bound:", len(allw), "in", len(orb), "classes")
	// the windows of the set of Theorem B with Phi >= bound must all have been found
	found := map[uint64]bool{}
	for _, r := range W {
		for _, x := range images(r.w) {
			found[x] = true
		}
	}
	need, got := 0, 0
	for _, w := range set27() {
		if fullV(w) >= T {
			need++
			if found[w] {
				got++
			}
		}
	}
	fmt.Println("windows of the set of Theorem B with Phi >= bound:", need, "found by the search:", got)
	finish(over == 0 && need == got)
}

func finish(ok bool) {
	if ok {
		fmt.Println("PASS")
		os.Exit(0)
	}
	fmt.Println("FAIL")
	os.Exit(1)
}

// the 27 windows of the set of Theorem B
func set27() []uint64 {
	A := map[int]bool{}
	for _, a := range []int{0, 1, 4, 6, 7, 9, 11, 13, 14, 16, 19, 20, 22, 25} {
		A[a] = true
	}
	var R []uint64
	for sh := 0; sh < 27; sh++ {
		var w uint64
		for i := 0; i < 64; i++ {
			if A[(sh+i%4+4*(i/4%4)+10*(i/16))%27] {
				w |= 1 << i
			}
		}
		R = append(R, w)
	}
	return R
}

func images(w uint64) []uint64 {
	var R []uint64
	for _, p := range [][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}} {
		for s := 0; s < 8; s++ {
			var r uint64
			for i := 0; i < 64; i++ {
				if w>>i&1 == 0 {
					continue
				}
				c := [3]int{i % 4, i / 4 % 4, i / 16}
				var e [3]int
				for k := 0; k < 3; k++ {
					e[k] = c[p[k]]
					if s>>k&1 == 1 {
						e[k] = 3 - e[k]
					}
				}
				r |= bit(e)
			}
			R = append(R, r)
		}
	}
	return R
}

func boxOf(w uint64) int64 { // value of the box at the corner 0,0 of w
	var l [4]int
	for z := 0; z < 4; z++ {
		q := int(w >> (16 * z))
		l[z] = q&7 | (q>>4&7)<<3 | (q>>8&7)<<6
	}
	return sc3(l[0], l[1], l[2]) + sc3(l[3], l[2], l[1]) - 648*hBox(l[0], l[1], l[2], l[3])
}

func selfTest() {
	x := uint64(88172645463325252)
	rnd := func() uint64 { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x }
	for it := 0; it < 3000; it++ {
		w := rnd()
		for k := 0; k < it%3; k++ {
			w &= rnd()
		}
		v := fullV(w)
		im := images(w)
		for _, y := range im {
			if fullV(y) != v {
				panic("Phi not invariant")
			}
		}
		var s int64
		for _, y := range [][3]int{{0, 1, 2}, {2, 1, 0}, {0, 2, 1}} {
			// bring axis y[2] to z
			var r uint64
			for i := 0; i < 64; i++ {
				if w>>i&1 == 1 {
					c := [3]int{i % 4, i / 4 % 4, i / 16}
					r |= bit([3]int{c[y[0]], c[y[1]], c[y[2]]})
				}
			}
			s += boxOf(r) + boxOf(reflX(r)) + boxOf(reflY(r)) + boxOf(reflX(reflY(r)))
		}
		if s != v {
			panic("decomposition")
		}
		if deg2(w) != slowDeg2(w) {
			panic("deg")
		}
	}
	hit := 0
	for _, w := range set27() {
		if deg2(w) && fullV(w) == 648*num/den*D {
			hit++
		}
	}
	fmt.Println("on 3000 random sets Phi is invariant and the mean of the 12 values chi; windows of the set of Theorem B with Phi = bound:", hit, "of 27")
}
