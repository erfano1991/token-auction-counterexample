#set document(
  author: "Erfan Oliaei",
  title: "A smooth counterexample for real-bid token auctions",
  description: "A two-token counterexample and an exact criterion for monotone representations.",
  keywords: ("token auctions", "mechanism design", "Lean 4", "Edition 1", "v1.0.0"),
  date: datetime(year: 2026, month: 11, day: 26),
)
#let edition-url = "https://github.com/erfano1991/token-auction-counterexample/releases/tag/v1.0.0"
#pdf.attach("lean-source.zip", relationship: "supplement", mime-type: "application/zip",
  description: "Lean 4 proof project, dependency manifest and verification commands")
#set page(paper: "a4", margin: (x: 24mm, top: 24mm, bottom: 23mm), numbering: "1", number-align: center)
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.66em)
#set heading(numbering: none)
#show heading.where(level: 1): it => block(above: 15pt, below: 6pt, text(size: 16pt, weight: "semibold", it.body))
#show link: it => text(fill: rgb("#1e4b67"), it)
#align(left)[#text(size: 25pt, weight: "bold")[A smooth counterexample for\ real-bid token auctions]]
#v(3pt)
#text(size: 12pt)[When can relabeling bids make the allocation monotone and preserve both payments?]
#v(5pt)
#text(size: 9.5pt, fill: rgb("#454545"))[Preparation by Erfan Oliaei · Edition 1 · 26 November 2026]
#v(7pt)
*Abstract.* A real-bid extension of a representation theorem for token auctions claims that a separate scalar relabeling for each bidder can make the allocation monotone while preserving all payments. We give a two-bidder, two-token counterexample with smooth probabilities and nonnegative smooth payments. If the other bidder's price distinguishes two bids at uncountably many scores, a representation would require uncountably many disjoint nonempty real intervals. For a family of positive opponent-dependent rates continuous on positive bids, we characterize exactly when a monotone representation exists. Both results have proofs in Lean 4.

= The statement under examination
Section 8.4 of Woodruff et al. [1] extends a theorem of Dütting et al. [2] from rational to real bids. Represent a binary distribution by the mass it assigns to its first token. A bidder with ideal mass $p$ weakly prefers $q$ to $q'$ exactly when $q$ lies between $p$ and $q'$, endpoints included. This is Definition 8.23 applied to both tokens. The relation is a partial order with closed graph.

In Definition 3.4 of [2], each ideal profile $(p,r)$ may have its own pair of bid maps $f,h$. The same maps must work at every $(b,c)$. Suppressing the fixed ideals, the two required equalities are
$ q(b,c) = tilde(q)(f(b),h(c)), quad z(b,c) = tilde(z)(f(b),h(c)), $
where $q$ specifies the full token distribution and $z = (z_1,z_2)$ contains *both expected payments*. Definition 8.24 compares a bidder's own bills as that bidder varies their own report with the opponent fixed. Definition 8.25 requires strict preference at one opponent bid to imply weak preference at every opponent bid. Theorem 8.35 asserts that these properties, a closed and antisymmetric preference order (A1–A2), and a Borel allocation (A3) suffice for such a representation with monotone aggregation (Definition 8.26) and monotone payments.

= A smooth mechanism
For $b,c >= 0$ and $p,r in [0,1]$, set $d=(p-r)^2$ and define
$ g(t)=t/(1+t)^2, quad u(b,c)=1/2+g(b)-g(c), $
$ q(b,c)=r+u(b,c)(p-r), quad z_1(b,c)= (d g(b))/(1+c), quad z_2(b,c)= (d g(c))/(1+b). $
The probability vector is $(q,1-q)$. The bound $0<=g<=1/4$ gives $1/4<=u<=3/4$, so $q$ lies between the two ideals. All three functions are smooth on a neighborhood of each nonnegative bid pair. When $p!=r$, increasing the first bidder's score moves the allocation toward $p$ and increases their payment in precisely the same order. The second bidder obeys the same rule with the roles swapped. Neither ordering depends on the opposing bid. When $p=r$, the probability is constant and both bills vanish. This verifies the input conditions for every ideal profile. Charging the same bill after either token realizes the displayed expected payments.

#pagebreak()
= Why every relabeling fails
*Theorem 1.* The mechanism on page 1 admits no strategically equivalent mechanism with monotone aggregation, already at $p=3/4$, $r=1/4$.

*Proof.* Fix the second bid at $c=1$. For $0<x<1$, the bids #box[$x$ and $1 \/ x$] have the same score, allocation and first bill. Their second bills differ, since $d g(1)>0$ and their denominators differ. In any representation the two first-bid labels $f(x)$ and $f(1/x)$ must therefore be distinct.

For $0<x<y<1$, both bids in the $y$ pair have a strictly higher score than either bid in the $x$ pair. This follows from
$ g(y)-g(x) = ((y-x)(1-x y))/((1+x)^2(1+y)^2). $
Take any bid $a$ from the $x$ pair and $b$ from the $y$ pair. If $f(b)<=f(a)$, monotonicity at $h(1)$ and preservation of the allocation would imply that bidder one weakly prefers $q(a,1)$ to $q(b,1)$. But $q(b,1)$ is strictly closer to the ideal on the same side. Thus $f(a)<f(b)$ for all four choices, even though target monotonicity was only weak.

Let $I_x$ be the open interval between $f(x)$ and $f(1/x)$ in either order. Every $I_x$ is nonempty, and the intervals are pairwise disjoint. Fix an enumeration of the rationals and associate to each interval its first rational. This injects $(0,1)$ into a countable set, a contradiction. $square$

*Where the published proof fails.* To define the transformed prices on the image of the bid maps, the proof of Theorem 8.35 infers equality of every bidder's payment from equality of allocations. When a bid changes and the allocation is fixed, Definition 8.24 gives equality of that bidder's own payment. In the following example, bidder one's payment agrees and bidder two's changes.
#align(center)[#table(columns: 4, inset: (x: 12pt, y: 5pt), stroke: (x: none, y: .4pt),
  [First bid $b$], [First-token mass], [First bill], [Second bill],
  [1/2], [35/72], [1/36], [1/24],
  [2],   [35/72], [1/36], [1/48],
)]
In this table $p=3/4$, $r=1/4$, and $c=1$. The contradiction uses only prices attained at original bid pairs. Allowing infinite prices elsewhere, as the source proof does, leaves it intact.

= An exact criterion for opponent-dependent prices
Replace the two prices by $d g(b) k(c)$ and $d g(c) k(b)$, keeping the same allocation. Assume $k$ is positive on #box[$[0,infinity)$] and continuous on #box[$(0,infinity)$]. Its value at zero may be any positive number.

*Theorem 2.* This family has a strategically equivalent mechanism with monotone allocation and monotone payments for every ideal profile if and only if
$ k(x)=k(1/x) quad "for every" quad x in (0,1). $

#pagebreak()
*Necessity.* At the full-support profile in Theorem 1, the two labels must be different at every point of the set
$ E = {x in (0,1) : k(x) != k(1/x)}. $
The same ordering proof gives a disjoint nonempty real interval for each point of $E$, so $E$ is at most countable. On $(0,1)$ the function $x |-> k(x) - k(1/x)$ is continuous. Its nonzero set $E$ is therefore open in the real line. A nonempty open subset of the real line is uncountable, so $E$ is empty.

*Sufficiency.* Set $f(b)=b$ for $0<=b<=1$ and $f(b)=1/b$ for $b>1$. The image is $[0,1]$. Each interior label $t$ has exactly two preimages, $t$ and $1/t$. The only preimage of $0$ is $0$, and the only preimage of $1$ is $1$. The score $g$ and the rate $k$ agree on each pair, so the allocation and both expected bills depend only on the two labels.

Write $M$ for the original allocation and both prices together. On the entire target bid space define $tilde(M)(s,t)=M(min(s,1),min(t,1))$. Since $min(f(b),1)=f(b)$, this gives $tilde(M)(f(b),f(c))=M(b,c)$ at every original bid pair. Target bids above one use the boundary value at one. The capped score is nondecreasing, and the opponent's positive rate stays fixed when a bidder varies their own report. This gives monotone allocation and payment monotonicity. $square$

The original rate $k(t)=1/(1+t)$ violates the criterion at every interior label. The constant rate $k equiv 1$ satisfies the criterion. Appendix A of [2] records the classical obstruction to representing uncountable lexicographic orders on the real line. Here the preference graph is closed, and the opponent's payment distinguishes tied bids. This is related to nonbossiness, a restriction on changes to other agents' outcomes when one's own outcome and price are fixed [3].

= Reproduction and scope
The attached #raw("lean-source.zip") and the #link(edition-url)[versioned GitHub release] contain the proofs. Extract the attachment, then run #raw("lake exe cache get"), #raw("lake build") and #raw("lake env lean Audit.lean"). In namespace #raw("TokenAuction"), #raw("Paper.real_bid_claim_fails") gives the counterexample, #raw("Paper.rate_criterion") gives the characterization and #raw("Paper.rate_criterion_extended") allows infinite target prices. #raw("AuditClosure.lean") checks the recursive dependencies and replays them in an empty kernel.

#text(size: 8pt)[Source ZIP SHA-256 · #raw(read("lean-source.sha256").trim())]

#text(size: 9.6pt)[
*References* \
#link("https://arxiv.org/html/2602.03837v3#Sx2.Thmtheorem35")[[1] D. P. Woodruff et al., _Accelerating Scientific Research with Gemini: Case Studies and Common Techniques_, arXiv:2602.03837v3 (2026), §8.4 by S. Zuo and D. P. Woodruff, Theorem 8.35.] \
#link("https://arxiv.org/html/2310.10826v3#S3.Thmtheorem4")[[2] P. Dütting, V. Mirrokni, R. Paes Leme, H. Xu and S. Zuo, _Mechanism Design for Large Language Models_ (WWW 2024), Definition 3.4, Theorem 3.5 and Appendix A.] \
#link("https://arxiv.org/abs/2307.11967")[[3] R. Paes Leme, J. Schneider and H. Zhang, _Nonbossy Mechanisms: Mechanism Design Robust to Secondary Goals_, arXiv:2307.11967.]
]
#v(6pt)
#text(size: 9pt, fill: rgb("#454545"))[*Acknowledgment.* I made extensive use of OpenAI Codex to search for the counterexample, develop the characterization and its proofs, formalize them in Lean, and draft and revise this note.]
#v(5pt)
#text(size: 8.5pt, fill: rgb("#454545"))[© 2026 Erfan Oliaei. Rights in the original material reserved. #link(edition-url)[Edition 1 · v1.0.0]]
