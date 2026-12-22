import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 3
Title "単射による可算性"

Introduction "
自分で番号付けを作る代わりに、すでに番号の付いた型 β に α を埋め込めるとします。β の番号を借りるとき、写像 f に単射性が必要なのはなぜでしょうか。
"

/-- 単射による可算性。 -/
Statement {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  Hint (strict := true) "βから自然数への単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Countable.exists_injective_nat {β} with ⟨g, hg⟩`"
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  Hint "自然数への単射の存在を示します。"
  Hint (hidden := true) "入力例　`apply (countable_iff_exists_injective {α}).mpr`"
  apply (countable_iff_exists_injective α).mpr
  Hint "二つの単射を合成します。"
  Hint (hidden := true) "入力例　`refine ⟨{g} ∘ {f}, ?_⟩`"
  refine ⟨g ∘ f, ?_⟩
  Hint "第16回の合成の単射性を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.compInjective {f} {g} {hf} {hg}`"
  exact TextII.compInjective f g hf hg

NewTheorem Countable.exists_injective_nat

Conclusion "
### 紙の証明
β から自然数への単射 g を一つ取ります。二つの元に同じ番号が付けば、g の単射性から f による像が等しくなり、さらに f の単射性から元が一致します。したがって `g ∘ f` が α の番号付けになります。
"
