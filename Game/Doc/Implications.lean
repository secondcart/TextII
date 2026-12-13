import Game.Topics.Connectives
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring.RingNF

/-- `exfalso` はゴールを False に変更します。新しい仮定は追加しません。 -/
TacticDoc exfalso
/-- `by_contra hnq` は命題 Q の否定を仮定し、矛盾を示す方針に変更します。任意の命題では古典論理を使います。 -/
TacticDoc by_contra
/-- `ring` は可換環などの多項式の等式を正規化によって証明します。証人の選択は自分で行います。 -/
TacticDoc ring
/-- 整数 n について `Even n ↔ n % 2 = 0` を示します。 -/
TheoremDoc Int.even_iff as "偶数と余り（Int.even_iff）"
/-- 整数 n について `Odd n ↔ n % 2 = 1` を示します。 -/
TheoremDoc Int.odd_iff as "奇数と余り（Int.odd_iff）"
/-- 整数 n について `¬ Even n ↔ Odd n` を示します。 -/
TheoremDoc Int.not_even_iff_odd as "偶数でないことと奇数（Int.not_even_iff_odd）"
/-- 偶数であることと2の倍数であることの同値です。 -/
TheoremDoc even_iff_two_dvd as "偶数と2の倍数（even_iff_two_dvd）"
/-- 古典論理における `¬ ¬ P ↔ P` です。 -/
TheoremDoc Classical.not_not as "二重否定の除去（Classical.not_not）"
/-- `h : P ↔ Q` から `h.mp : P → Q` を取り出します。 -/
TheoremDoc Iff.mp as "同値の順方向（Iff.mp）"
/-- `h : P ↔ Q` から `h.mpr : Q → P` を取り出します。 -/
TheoremDoc Iff.mpr as "同値の逆方向（Iff.mpr）"
