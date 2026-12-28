import Game.Topics.Connectives
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring.RingNF

/-- `exfalso` はゴールを False に変更します。新しい仮定は追加しません。 -/
TacticDoc exfalso
/-- `by_contra hnq` は命題 Q の否定を仮定し、矛盾を示す方針に変更します。任意の命題では古典論理を使います。 -/
TacticDoc by_contra
/-- `ring` は可換環などの多項式の等式を正規化によって証明します。証人の選択は自分で行います。 -/
TacticDoc ring
/-- `Int.even_iff : Even n ↔ n % 2 = 0`

整数 n の偶奇を余りで調べます。`rw [Int.even_iff]` で、偶数であることを 2 で割った余りが 0 という等式に直せます。 -/
TheoremDoc Int.even_iff as "偶数と余り（Int.even_iff）"
/-- `Int.odd_iff : Odd n ↔ n % 2 = 1`

整数 n について、`h : Odd n` から `Int.odd_iff.mp h` で余りの等式を取り出せます。負の奇数も 2 で割った余りは 1 です。 -/
TheoremDoc Int.odd_iff as "奇数と余り（Int.odd_iff）"
/-- `Int.not_even_iff_odd : ¬ Even n ↔ Odd n`

整数 n について、`h : ¬ Even n` から `Int.not_even_iff_odd.mp h` で奇数だと分かります。逆向きは `.mpr` を使います。 -/
TheoremDoc Int.not_even_iff_odd as "偶数でないことと奇数（Int.not_even_iff_odd）"
/-- `even_iff_two_dvd : Even n ↔ 2 ∣ n`

自然数や整数で、偶数と 2 の倍数を読み替えます。`h : Even n` から `even_iff_two_dvd.mp h` で `2 ∣ n` が得られます。 -/
TheoremDoc even_iff_two_dvd as "偶数と2の倍数（even_iff_two_dvd）"
/-- `Classical.not_not : ¬ ¬ P ↔ P`

`h : ¬ ¬ P` から `Classical.not_not.mp h` で P を導く向きに古典論理を使います。P から二重否定を導く向きには排中律は要りません。 -/
TheoremDoc Classical.not_not as "二重否定の除去（Classical.not_not）"
/-- `Iff.mp : (P ↔ Q) → P → Q`

`h : P ↔ Q` と `hp : P` があるとき、`h.mp hp` は Q の証明です。左から右へ進みます。 -/
TheoremDoc Iff.mp as "同値の順方向（Iff.mp）"
/-- `Iff.mpr : (P ↔ Q) → Q → P`

`h : P ↔ Q` と `hq : Q` があるとき、`h.mpr hq` は P の証明です。右から左へ進みます。 -/
TheoremDoc Iff.mpr as "同値の逆方向（Iff.mpr）"
