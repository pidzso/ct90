// Verifies the certificate of Proposition 7.2: Phi(S) <= 14/27 for every pseudosnake S of the window U = {0,1,2,3}^3.
//
// usage: verify_search certificate [a b d]
//
// With the arguments a b d the integer d is added to the value of the entry "g a b" after reading; this is the control.
// The format of the certificate, with the order of the bits, is described in the README of the package. All decisions are made in
// 64 bit integers, after multiplication by 648 D, where D is the common denominator.
//
// Search. For a subcube c let I_c = 27 D psi_c. For the 12 pairs c, c' of neighbouring subcubes let Y = I_c + I_c' - 648 (h1+h2), where
// h1, h2 are D phi of the two blocks of the pair. Then Y = 54 D chi, and 648 D Phi is the sum of the 12 numbers Y. Phi >= p/q means that
// the mean of the Y is at least M = 54 D p/q. By symmetry the largest Y may be assumed at the pair (0,1) along the x-axis, with
// I_0 >= I_1. The other subcubes are added one by one. A branch is cut only if some Y is greater than the assumed largest value top, or if
// the sum of top - Y over the known pairs exceeds 12 (top - M).
package main

import (
	"bufio"
	"fmt"
	"io"
	"math/bits"
	"os"
	"sort"
	"time"
)

type P3 = [3]int

func main() {
	var da, db int
	var dn int64
	if len(os.Args) == 5 {
		fmt.Sscan(os.Args[2], &da)
		fmt.Sscan(os.Args[3], &db)
		fmt.Sscan(os.Args[4], &dn)
	}
	fl, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	rd := bufio.NewReader(fl)
	var D, p, q int64
	if c, _ := fmt.Fscan(rd, &D, &p, &q); c != 3 || D <= 0 || q <= 0 {
		panic("malformed first line of the certificate")
	}
	if 54*D*p%q != 0 {
		panic("D not divisible")
	}
	M := 54 * D * p / q
	g := make([]int64, 1<<18)
	gs := make([]bool, 1<<18)
	f := make([]int64, 1<<24)
	fs := make([]bool, 1<<24)
	sq := func(h, m int) int {
		r := 0
		for i := 0; i < 9; i++ {
			if m>>i&1 == 1 {
				u, v := i%3, i/3
				if h&1 == 1 {
					u = 2 - u
				}
				if h&2 == 2 {
					v = 2 - v
				}
				if h&4 == 4 {
					u, v = v, u
				}
				r |= 1 << (u + 3*v)
			}
		}
		return r
	}
	re := func(h, m int) int {
		r := 0
		for k := 0; k < 12; k++ {
			if m>>k&1 == 1 {
				i, j := k%3, k/3
				if h&1 == 1 {
					i = 2 - i
				}
				if h&2 == 2 {
					j = 3 - j
				}
				r |= 1 << (i + 3*j)
			}
		}
		return r
	}
	put := func(t []int64, s []bool, k int, n int64) {
		if s[k] && t[k] != n {
			panic("inconsistent certificate")
		}
		t[k], s[k] = n, true
	}
	ng, nf := 0, 0
	for {
		var ty string
		var a, b int
		var n int64
		c, err := fmt.Fscan(rd, &ty, &a, &b, &n)
		if c == 0 && err == io.EOF {
			break
		}
		if c != 4 || (ty != "g" && ty != "f") || a < 0 || b < 0 || (ty == "g" && (a > 511 || b > 511)) || a > 4095 || b > 4095 {
			panic("malformed line in the certificate")
		}
		if ty == "g" {
			ng++
			if dn != 0 && a == da && b == db {
				n += dn
				fmt.Println("control: the value of the entry g", a, b, "is changed by", dn, "/ D")
			}
			for h := 0; h < 8; h++ {
				put(g, gs, sq(h, a)<<9|sq(h, b), n)
				put(g, gs, sq(h, b)<<9|sq(h, a), -n)
			}
		} else {
			nf++
			for h := 0; h < 4; h++ {
				put(f, fs, re(h, a)<<12|re(h, b), n)
			}
		}
	}
	var fmin, fmax int64
	for _, v := range f {
		if v < fmin {
			fmin = v
		}
		if v > fmax {
			fmax = v
		}
	}
	slack := 1296 * (fmax - fmin) // 648 |h1+h2| is at most this
	// 3-cube: cell (x,y,z) = x+3y+9z ; validity and score
	var nb [27]uint32
	for a := 0; a < 27; a++ {
		for b := 0; b < 27; b++ {
			d := 0
			for i, t := 0, 1; i < 3; i, t = i+1, t*3 {
				e := a/t%3 - b/t%3
				d += e * e
			}
			if d == 1 {
				nb[a] |= 1 << b
			}
		}
	}
	valid := func(s uint32) bool {
		for r := s; r != 0; r &= r - 1 {
			if bits.OnesCount32(s&nb[bits.TrailingZeros32(r)]) > 2 {
				return false
			}
		}
		return true
	}
	// split[ax][z][m]: contribution of the z-layer m to the three 9-bit layers orthogonal to ax
	var split [3][3][512]uint32
	for ax := 0; ax < 3; ax++ {
		for c := 0; c < 27; c++ {
			x := P3{c % 3, c / 3 % 3, c / 9}
			bit := uint32(1) << (9*x[ax] + x[(ax+1)%3] + 3*x[(ax+2)%3])
			for m := 0; m < 512; m++ {
				if m>>(c%9)&1 == 1 {
					split[ax][c/9][m] |= bit
				}
			}
		}
	}
	score := func(s uint32) int64 {
		t := int64(bits.OnesCount32(s)) * D
		for ax := 0; ax < 3; ax++ {
			l := split[ax][0][s&511] | split[ax][1][s>>9&511] | split[ax][2][s>>18]
			mid := l >> 9 & 511
			t -= 27 * (g[(l&511)<<9|mid] + g[l>>18<<9|mid])
		}
		return t
	}
	// all extensions of a 2-layer slab (k = layer1 | layer2<<9) by a third layer, by descending score
	type ex struct {
		m uint16
		v int64
	}
	start := make([]int, 1<<18+1)
	var list []ex
	total := 0
	for k := 0; k < 1<<18; k++ {
		start[k] = len(list)
		if valid(uint32(k)) {
			for m := 0; m < 512; m++ {
				if s := uint32(k | m<<18); valid(s) {
					list = append(list, ex{uint16(m), score(s)})
					total++
				}
			}
			l := list[start[k]:]
			sort.Slice(l, func(i, j int) bool { return l[i].v > l[j].v })
		}
	}
	start[1<<18] = len(list)
	fmt.Println("certificate: D =", D, "bound", p, "/", q, "values of g:", ng, "values of f:", nf, "pseudosnakes of a subcube:", total)
	// window cells x+4y+16z
	id := func(x P3) int { return x[0] + 4*x[1] + 16*x[2] }
	off := func(c int) P3 { return P3{c & 1, c >> 1 & 1, c >> 2 & 1} }
	sub := func(c int, w uint64) uint32 {
		o := off(c)
		w >>= uint(id(o))
		r := uint32(0)
		for z := 0; z < 3; z++ {
			for y := 0; y < 3; y++ {
				r |= uint32(w>>(4*y+16*z)&7) << (3*y + 9*z)
			}
		}
		return r
	}
	// blocks: pair (c, c+e_a); blk[c][a][i] gathers the 36 cells of the layers A,B,C
	type blk [4][65536]uint64
	var B [8][3][2]*blk
	for c := 0; c < 8; c++ {
		o := off(c)
		for a := 0; a < 3; a++ {
			if o[a] == 1 {
				continue
			}
			for i := 0; i < 2; i++ {
				t := (a + 1 + i) % 3
				d := 3 - a - t
				T := new(blk)
				for l := 0; l < 3; l++ {
					for u := 0; u < 3; u++ {
						for v := 0; v < 4; v++ {
							var x P3
							x[t] = l
							if o[t] == 1 {
								x[t] = 3 - l
							}
							x[d], x[a] = o[d]+u, v
							n := id(x)
							for m := 0; m < 65536; m++ {
								if m>>(n%16)&1 == 1 {
									T[n/16][m] |= 1 << (12*l + u + 3*v)
								}
							}
						}
					}
				}
				B[c][a][i] = T
			}
		}
	}
	hh := func(T *blk, w uint64) int64 {
		k := T[0][w&65535] | T[1][w>>16&65535] | T[2][w>>32&65535] | T[3][w>>48]
		a, b, c := k&4095, k>>12&4095, k>>24
		return f[a<<12|b] - f[b<<12|c]
	}
	Y := func(c, a int, Ic, Id int64, w uint64) int64 {
		return Ic + Id - 648*(hh(B[c][a][0], w)+hh(B[c][a][1], w))
	}
	// new layer along axis a (subcube offset 1 on a, 0 elsewhere) and the slab it extends, frame (a+1, a+2)
	var put3 [3][512]uint64
	var cells [3][18]int
	for a := 0; a < 3; a++ {
		for i := 0; i < 9; i++ {
			var x P3
			x[(a+1)%3], x[(a+2)%3] = i%3, i/3
			for l := 1; l <= 2; l++ {
				x[a] = l
				cells[a][9*(l-1)+i] = id(x)
			}
			x[a] = 3
			for m := 0; m < 512; m++ {
				if m>>i&1 == 1 {
					put3[a][m] |= 1 << id(x)
				}
			}
		}
	}
	slab := func(a int, w uint64) int {
		k := 0
		for i, c := range cells[a] {
			k |= int(w>>c&1) << i
		}
		return k
	}
	// remaining new cells of the subcubes 3,5,6,7
	var opt [8][]uint64
	for _, c := range []int{3, 5, 6, 7} {
		var nw []int
		o := off(c)
		for i := 0; i < 27; i++ {
			x := P3{o[0] + i%3, o[1] + i/3%3, o[2] + i/9}
			k := 0
			for j := 0; j < 3; j++ {
				if x[j] == 3 {
					k++
				}
			}
			// cells with coordinate 3 exactly on the axes of c are new
			if k == bits.OnesCount(uint(c)) {
				nw = append(nw, id(x))
			}
		}
		for m := 0; m < 1<<len(nw); m++ {
			var w uint64
			for j, n := range nw {
				if m>>j&1 == 1 {
					w |= 1 << n
				}
			}
			opt[c] = append(opt[c], w)
		}
	}
	t0 := time.Now()
	viol, tight, pairs, nodes := 0, 0, 0, 0
	var worst int64 = -1 << 62
	tightSet := map[uint64]bool{}
	var I [8]int64
	var top int64
	var rec func(c int, w uint64, def int64)
	rec = func(c int, w uint64, def int64) {
		if c == 8 {
			s := 12*top - def // sum of the 12 Y
			if s > worst {
				worst = s
			}
			if s > 12*M {
				viol++
			} else if s == 12*M {
				tight++
				tightSet[w] = true
			}
			return
		}
		nodes++
		lim := 12 * (top - M)
		if c == 2 || c == 4 {
			a := c / 2
			k := slab(a, w)
			for _, e := range list[start[k]:start[k+1]] {
				if def+top-(e.v+I[0]+slack) > lim {
					break
				}
				w2 := w | put3[a][e.m]
				y := Y(0, a, I[0], e.v, w2)
				if y > top || def+top-y > lim {
					continue
				}
				I[c] = e.v
				rec(c+1, w2, def+top-y)
			}
			return
		}
		for _, e := range opt[c] {
			w2 := w | e
			s := sub(c, w2)
			if !valid(s) {
				continue
			}
			v := score(s)
			d := def
			ok := true
			for a := 0; a < 3 && ok; a++ {
				if c>>a&1 == 1 {
					j := c ^ 1<<a
					y := Y(j, a, I[j], v, w2)
					d += top - y
					ok = y <= top && d <= lim
				}
			}
			if ok {
				I[c] = v
				rec(c+1, w2, d)
			}
		}
	}
	for k := 0; k < 1<<18; k++ { // first subcube, layers along x in the frame (y,z)
		for _, e := range list[start[k]:start[k+1]] {
			if 2*e.v+slack < M {
				break
			}
			var w uint64
			for i := 0; i < 9; i++ {
				b1, b2, b3 := uint64(k>>i&1), uint64(k>>(i+9)&1), uint64(e.m>>i&1)
				w |= (b1 | b2<<1 | b3<<2) << (4*(i%3) + 16*(i/3))
			}
			for _, e1 := range list[start[k>>9|int(e.m)<<9]:start[(k>>9|int(e.m)<<9)+1]] {
				if e1.v > e.v {
					continue
				}
				if e.v+e1.v+slack < M {
					break
				}
				w2 := w | put3[0][e1.m]
				y := Y(0, 0, e.v, e1.v, w2)
				if y < M {
					continue
				}
				pairs++
				top = y
				I[0], I[1] = e.v, e1.v
				rec(2, w2, 0)
			}
		}
	}
	fmt.Println("pseudosnakes of the first box:", pairs, "nodes of the search:", nodes, "seconds:", int(time.Since(t0).Seconds()))
	fmt.Println("sets S reached with Phi(S) > bound:", viol, "with Phi(S) = bound:", tight, "different ones:", len(tightSet))
	fmt.Println("largest value of 648 D (Phi(S) - bound) among them:", worst-12*M)
	if viol > 0 {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
