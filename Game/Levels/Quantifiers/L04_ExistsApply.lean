import Game.Topics.Quantifiers

World "Quantifiers"
Level 4
Title "存在命題から条件の一部を取り出す"

Introduction "
制限付き存在量化は所属条件と性質の連言です。仮定から証人と条件を取り出し、同じ証人を結論に使います。
"

/-- 存在命題から条件の一部を取り出す。 -/
Statement {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  Hint (strict := true) "仮定から、ある元とその所属、さらに二つの性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hxA, hp, hq⟩`"
  rcases h with ⟨x, hxA, hp, hq⟩
  Hint (strict := true) "P を満たす候補には、すでに P と Q の両方を満たした同じ元を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{x}, ?_⟩`"
  refine ⟨x, ?_⟩
  Hint (strict := true) "必要な情報は A への所属と P の証明です。Q の証明は使わずに済みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hxA}, {hp}⟩`"
  exact ⟨hxA, hp⟩

Conclusion "
### 紙の証明
仮定から、A に属し P と Q の両方を満たす元 x を一つ取る。この同じ元はもちろん P を満たしているので、求める存在命題の証人として x を使える。
"
