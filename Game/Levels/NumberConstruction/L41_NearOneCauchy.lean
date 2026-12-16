import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 41
Title "1に近づく列はCauchy列"

Introduction "
数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

誤差を半分にして逆数の評価を得ます。
"

/-- 1に近づく列はCauchy列。 -/
Statement : TextII.RatCauchy TextII.nearOne := by
  Hint (strict := true) "任意の正の誤差を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "誤差を半分にして逆数の評価を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.recipSmall ({ε} / 2) (by linarith) with ⟨N, hN⟩`"
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  Hint (strict := true) "その添字を使います。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint (strict := true) "二つの十分先の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro m n hm hn`"
  intro m n hm hn
  Hint (strict := true) "第一の逆数の評価です。途中で使う `|TextII.recip {m}| < {ε} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ha := {hN} {m} {hm}`"
  have ha := hN m hm
  Hint (strict := true) "第二の逆数の評価です。途中で使う `|TextII.recip {n}| < {ε} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := {hN} {n} {hn}`"
  have hb := hN n hn
  Hint (strict := true) "定数1が打ち消し合います。途中で使う `TextII.nearOne {m} - TextII.nearOne {n} = TextII.recip {m} - TextII.recip {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : TextII.nearOne {m} - TextII.nearOne {n} = TextII.recip {m} - TextII.recip {n} := by unfold TextII.nearOne; ring`"
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  Hint (strict := true) "差を書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{he}]`"
  rw [he]
  Hint (strict := true) "0を経由する三角不等式です。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := abs_sub_le (TextII.recip {m}) 0 (TextII.recip {n})`"
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  Hint (strict := true) "0との差と絶対値の符号を整理します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [sub_zero, zero_sub, abs_neg] at {ht}`"
  rw [sub_zero, zero_sub, abs_neg] at ht
  Hint (strict := true) "二つの評価を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewDefinition TextII.nearOne
NewTheorem TextII.recipSmall abs_neg sub_zero zero_sub

Conclusion "
### 証明を振り返る
1 + 1/(n + 1) の二項を引くと定数項 1 が消えます。二つの逆数をともに ε/2 未満にすれば、差の絶対値を ε 未満に抑えられます。
"
