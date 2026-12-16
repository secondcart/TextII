import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 55
Title "共通列挙規則の全射性"

Introduction "
正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

式を整理して `↑(TextII.intEquiv.symm (TextII.intEquiv r.num)) / ↑r.den = r` という形で考えてみましょう。
"

/-- 共通列挙規則の全射性。 -/
Statement : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  Hint (strict := true) "任意の有理数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro r`"
  intro r
  Hint (strict := true) "分母と分子の番号を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨(⟨{r}.den, {r}.den_pos⟩, TextII.intEquiv {r}.num), ?_⟩`"
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  Hint (strict := true) "共通列挙規則を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.commonEnumeration]`"
  simp only [TextII.commonEnumeration]
  Hint (strict := true) "整数の番号付けの逆写像によって分子を復元します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intEquiv.symm_apply_apply]`"
  rw [TextII.intEquiv.symm_apply_apply]
  Hint (strict := true) "目標は `↑{r}.num / ↑{r}.den = {r}` です。元の有理数になります。"
  Hint (hidden := true) (strict := true) "入力例　`exact Rat.num_div_den {r}`"
  exact Rat.num_div_den r

NewDefinition TextII.commonEnumeration
NewTheorem TextII.exercise19_9

Conclusion "
### 紙の証明
有理数 r の分母を第一の入力に、分子を整数の番号付けで変換した番号を第二の入力に選ぶ。番号を整数へ戻すと元の分子を得るため、出力は r に一致する。
"
