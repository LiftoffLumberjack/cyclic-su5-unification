# A sharp bound on the first dangerous hit

**Status.** Hand proof for the ordinary cyclic test. The Lean declaration `reaches_iff_bound` gives a separate general bound for an individual target. The sharper statement proved here uses relations between several targets. Lean proves the same sharp maximum by a different argument in [Sharp.lean](../lean/Sharp.lean). The scripts reconstruct finite cases.

## Statement

For a complete charge record of cyclic order n, let D be the least number of insertions making **any** of the six specified dangerous superpotential terms possible. Record an already allowed term as D = 0. Omit records where no such occurrence is possible. Requiring the two Kähler terms to be absent directly does not change the following maximum. For every n ≥ 10, writing m = floor(n/2),

    max D = m − 1 − [5 divides n].

The maximum is over labeled records with the two nonempty matter sets and both Higgs fields. There is no requirement of a direct top Yukawa. Additional witnesses below have the direct top term for every n ≥ 11 with 5 not dividing n.

## Identities

Let S consist of zero and all Yukawa charges. Thus kS is the support of sums with at most k insertions. Fix any matter labels f,t. Write

    A = 2t − u,   B = d + f + t,   s = A + B,
    x = d − u,   y = f − u.

The six targets obtained using these labels are

    μ = x,   β = y,   W4 = x + y,
    W1 = s − x,   W2 = s − y,   Λ = B + y − x.

Also K1 = A − y, K2 = B − y and 5t = 2A + B − x − y. Direct substitution verifies all identities. If k ≥ 1 and no target is in kS, the three residues x,y,x+y are pairwise distinct. Indeed x and y are nonzero, and equality x=y would put Λ=B in S. Consequently |kS| ≤ n−3.

## Sumset estimate

Let H be the stabilizer of kS. For every j ≤ k the stabilizer of jS is contained in H since (jS)+(k−j)S = kS. In the quotient by H, kS has trivial stabilizer and so do all earlier powers. Repeated application of Kneser's addition theorem in this quotient gives

    |kS| ≥ |H| (k (|S+H| / |H| − 1) + 1).

See Matt DeVos, [A short proof of Kneser's addition theorem for abelian groups](https://arxiv.org/abs/1303.3539). When S generates the full group, |S| ≥ 3 and kS is proper, the estimate gives |kS| ≥ 2k+1. If H is nontrivial, it gives at least 2k+2.

## First upper bound

Suppose a finite hit occurs but none occurs by k = m−1. If S generates a proper subgroup, its order is at most m and all its residues are reached by step m−1. This follows by deleting loops from a shortest path starting at zero. If S generates the full group and has at least three elements, |kS| ≥ 2m−1 > n−3. Both cases are impossible.

Otherwise normalize the generator to 1 so S = {0,1}. Each of A,B is zero or one. The residues x,y,s−x,s−y avoid [0,m−1], so the integer representatives of x and y lie in [m,n+s−m]. Distinctness now gives

    n ≤ 2m+1 ≤ x+y ≤ 2n+2s−2m−1 ≤ n+4.

Thus W4 is hit by step 4, a contradiction.

## Additional upper bound when 5 divides n

Set k = m−2 ≥ 3 and suppose D > k is finite. There are three cases.

**A proper generated subgroup.** It must have order at least k+2 = m. This is only possible for n=2m with subgroup order m. In that subgroup, a third member of S would give at least m residues by step m−2 because every step increases the support until it fills the subgroup. Normalize its nonzero generator to 2 by a unit modulo n. This normalization exists since a unit modulo m can be lifted to an odd unit modulo 2m by choosing one of its two lifts. Thus S={0,2}. The only missing even residue at step k is −2. If x is even, both x and s−x must be −2, forcing s=−4, impossible since s is 0, 2 or 4 modulo n ≥ 10. Similarly y is odd. Therefore x+y is even and must be −2. But 5t=2A+B+2 belongs to {2,4,6,8}, impossible modulo 5.

**One full generator.** Normalize S={0,1}. The distinct integer representatives of x,y lie in [m−1,n+s−m+1]. Their sum z satisfies

    2m−1 ≤ z ≤ 2n+2s−2m+1.

If z<n, then z=n−1 or n−2. Since 5t=2A+B−z and 5 divides n, the only possibility is z=n−2 with n odd and A=B=1. Then x,y are m−1 and m in some order, so Λ=B+y−x is 0 or 2.

If z≥n, then z−n ≤ 6, which puts W4 in kS for n≥20. For n=15 only z−n=6 remains, requiring A=B=1 and x,y equal to 10 and 11 in some order, again making Λ equal 0 or 2. For n=10, one requires 4 ≤ z−n ≤ 5 and therefore s=2. Now 2A+B=3 is incongruent to either 4 or 5 modulo 5. This exhausts the case.

**At least two nonzero sources generating the full group.** The inequality |kS| ≤ n−3 forces trivial stabilizer. For even n an H of size at least two gives at least 2k+2=n−2 elements. For odd n a nontrivial H gives at least 3(k+1)=3(m−1)>n−3. Four or more elements of S would give |kS| ≥ 3k+1 > n−3. Hence |S|=3. If |2S|=6, combine floor(k/2) copies of 2S and any remaining copy of S. Kneser's theorem gives at least 2k+1+floor(k/2) elements. This exceeds n−3 for even n, and also for odd n ≥ 15. Thus |2S| ≤ 5.

A collision between the six unordered pair sums of three elements must involve two disjoint pairs, after cancelling shared terms. Therefore S is a three-term arithmetic progression or two of its elements differ by an element of order two.

* In an arithmetic progression the common difference generates the group because S contains zero and generates. After normalization S={0,1,2} or S={−1,0,1}. For the former kS=[0,2k]. The missing residues are the last three or four. Both s−x and s−y, as ordinary representatives, are at most 7 in the even case and 8 in the odd case. At most one such residue is missing for even n ≥ 10 and none for odd n ≥ 15. They are distinct, a contradiction. For the latter the missing interval is [m−1,n−m+1]. The sum of two of its members differs from n by at most 3, so W4 is in kS.
* An order-two difference requires n=2m. Then S={0,m,g} or {0,g,g+m}, where g generates modulo m. Measure residues modulo m in units of g. For S={0,m,g}, the missing residues lie over m−1 (both lifts) and m−2 (one lift), by counting copies of g and whether a copy of m can still be added. For x, y and x+y all to be missing, both x and y must project to m−1. But s−x and s−y are distinct with common projection in {1,2,3}. The only projection with two missing lifts is m−1 ≥ 4. For S={0,g,g+m}, both lifts are reached over each projection 1 through k. The remaining gaps are both lifts over m−1 and the single nonzero lift over zero. At least one of x,y must project to m−1. Its complement under subtraction from s projects to 1, 2 or 3, already reached.

This proves the sharper upper bound.

## Witnesses attaining the bound

Take singleton matter sets, u=2t−1, d=u+x, f=u+y. Thus A=1. Choose the following residues.

| Condition | x | y | Choice of t |
| --- | --- | --- | --- |
| 5 does not divide n | m | m−1 | 5t=3−2m |
| 5 divides n | n−m−1 | m−2 | t=1 |

In either case B=0. The six targets are x,y,x+y,1−x,1−y,y−x. Their smallest nonnegative representative is y. The two Kähler charges 1−y and −y are nonzero. This proves attainment.

For even n=2m ≥ 12 with 5 not dividing n, a direct top alternative uses 5t=4, u=2t, f=u−3, d=2−f−t. Here A=0, B=2, x=1, y=−3. Thus μ,β,W1,W2 are odd and Λ=W4=−2. K1=3 and K2=5 are nonzero. The first hit has depth m−1.

For odd n=2m+1 ≥ 11 with 5 not dividing n, set 5t=2, u=2t, d=u+m+1, f=u+m−1. Then A=0, B=1, x=m+1 and y=m−1. Both W4 and Λ equal −1. The remaining charges are W1=−m, W2=2−m, K1=1−m and K2=2−m. The first hit again has depth m−1.
