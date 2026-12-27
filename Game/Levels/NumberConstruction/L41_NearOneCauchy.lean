import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 41
Title "1 に近づく列は Cauchy 列"

Introduction "
第40問の逆数を 1 に足した列 `TextII.nearOne` を考えます。二項がどちらも 1 に近いとき、二項どうしの距離も小さくなるでしょうか。
"

/-- 1 に近づく列は Cauchy 列。 -/
Statement : TextII.RatCauchy TextII.nearOne := by
  Hint "任意の正の誤差に対して、開始番号を探します。"
  Hint (hidden := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "二項の誤差の合計を抑えるため、第40問に半分の誤差を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.recipSmall ({ε} / 2) (by linarith) with ⟨N, hN⟩`"
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  Hint "一つの評価がどの項にも使えます。取り出した番号をそのまま使います。"
  Hint (hidden := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint "その番号以降で二つの添字を自由に選びます。"
  Hint (hidden := true) "入力例　`intro m n hm hn`"
  intro m n hm hn
  Hint (strict := true) "最初の添字で、逆数の絶対値を抑えます。"
  Hint (hidden := true) (strict := true) "入力例　`have ha := {hN} {m} {hm}`"
  have ha := hN m hm
  Hint (strict := true) "もう一方の添字でも同じ評価を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := {hN} {n} {hn}`"
  have hb := hN n hn
  Hint (strict := true) "二項の差を取ると、両方に加えた 1 はどうなりますか。逆数の差との等式を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`have he : TextII.nearOne {m} - TextII.nearOne {n} = TextII.recip {m} - TextII.recip {n} := by unfold TextII.nearOne; ring`"
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  Hint "目標を二つの逆数の差についての不等式に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{he}]`"
  rw [he]
  Hint (strict := true) "逆数どうしの距離を 0 を経由して評価する三角不等式を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := abs_sub_le (TextII.recip {m}) 0 (TextII.recip {n})`"
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  Hint "0 との差と負号を整理し、二つの逆数の絶対値だけを残します。"
  Hint (hidden := true) "入力例　`rw [sub_zero, zero_sub, abs_neg] at {ht}`"
  rw [sub_zero, zero_sub, abs_neg] at ht
  Hint "それぞれが誤差の半分未満であることを、三角不等式と合わせます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewDefinition TextII.nearOne
NewTheorem TextII.recipSmall abs_neg sub_zero zero_sub

Conclusion "
### 証明を振り返る
1 + 1/(n + 1) の二項を引くと、共通の 1 は消えます。第40問で二つの逆数の絶対値をそれぞれ ε/2 未満にすれば、三角不等式によって二項の距離は ε 未満です。
"
