import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 61
Title "√2 の切断の上界を見つける"

Introduction "
第60問の切断を上から抑える有理数を探します。正の s で s² > 2 と分かっていれば、切断のどの元も s 以下と言えるでしょうか。
"

/-- √2 の切断の上界を見つける。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  Hint "切断の任意の元について、上界の条件を示します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "所属の仮定を、非正か平方が 2 未満かという選言に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut] at {hx}`"
  rw [TextII.mem_sqrtCut] at hx
  Hint "どちらの理由で切断に属したかによって、使える評価が違います。"
  Hint (hidden := true) "入力例　`rcases {hx} with h | h`"
  rcases hx with h | h
  Hint "非正の数は正の候補を超えません。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "もう一方では平方を比べます。求める不等式が崩れると仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "大小を判定し、候補よりも切断の元のほうが大きいという形にします。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt : {s} < {x} := lt_of_not_ge {hn}`"
  have hlt : s < x := lt_of_not_ge hn
  Hint "両方が正なら、大きい数の平方のほうが大きくなります。平方の差を因数分解して矛盾を示します。"
  Hint (hidden := true) "入力例　`nlinarith [mul_pos (show 0 < {x} - {s} by linarith) (show 0 < {x} + {s} by linarith)]`"
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

NewTheorem TextII.sqrtCutIsCut

Conclusion "
### 証明を振り返る
切断の元が非正なら正の s 以下です。正の元 x が s を超えると、x² > s² > 2 となり、所属条件と矛盾します。よって s は上界です。ここで使った背理法の対象 `x ≤ s` は有理数の大小なので判定できます。
"
