import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 45
Title "有理数は可算無限"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

有理数から自然数への単射を得ます。
"

/-- 有理数は可算無限。 -/
Statement : TextII.CountablyInfinite ℚ := by
  Hint (strict := true) "証明済みの可算性を局所型クラスとして利用します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable ℚ := TextII.rationalsCountable`"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint (strict := true) "有理数から自然数への単射を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩`"
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  Hint (strict := true) "二方向の単射から全単射を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) {f} TextII.natRatInj {hf} with ⟨g, hg⟩`"
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  Hint (strict := true) "目標は `TextII.CountablyInfinite ℚ` です。可算無限性を結論づけます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Equiv.ofBijective {g} {hg}⟩`"
  exact ⟨Equiv.ofBijective g hg⟩

NewTheorem TextII.natRatInj

Conclusion "
### 紙の証明
有理数の可算性から有理数を自然数へ送る単射が得られる。逆に自然数は分母 1 の有理数として埋め込める。両方向の単射に Schröder–Bernstein の定理を使うと、自然数から有理数への全単射を得る。
"
