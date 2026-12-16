import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 3
Title "単射による可算性"

Introduction "
「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

自然数への単射の存在を示します。
"

/-- 単射による可算性。 -/
Statement {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  Hint (strict := true) "βから自然数への単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Countable.exists_injective_nat {β} with ⟨g, hg⟩`"
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  Hint (strict := true) "自然数への単射の存在を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (countable_iff_exists_injective {α}).mpr`"
  apply (countable_iff_exists_injective α).mpr
  Hint (strict := true) "二つの単射を合成します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{g} ∘ {f}, ?_⟩`"
  refine ⟨g ∘ f, ?_⟩
  Hint (strict := true) "第16回の合成の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.compInjective {f} {g} {hf} {hg}`"
  exact TextII.compInjective f g hf hg

NewTheorem Countable.exists_injective_nat

Conclusion "
### 紙の証明
β が可算なら β から自然数への単射がある。その前に α から β への単射 f を合成する。合成も単射なので、α の各元にも重複しない自然数の番号が付く。
"
