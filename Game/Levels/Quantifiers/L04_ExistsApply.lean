import Game.Topics.Quantifiers

World "Quantifiers"
Level 4
Title "存在命題から条件の一部を取り出す"

Introduction "
制限付き存在量化は所属条件と性質の連言です。仮定から証人と条件を取り出し、同じ証人を結論に使います。
"

/-- 存在命題から条件の一部を取り出す。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨x, hxA, hp, hq⟩` で証人と3条件を取り出します。"
  rcases h with ⟨x, hxA, hp, hq⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "同じ証人を選びます。`refine ⟨{x}, ?_⟩`。"
  refine ⟨x, ?_⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "所属と P の両方を `exact ⟨{hxA}, {hp}⟩` で渡します。"
  exact ⟨hxA, hp⟩

Conclusion "
Q の証明は結論では要求されません。必要な情報だけを再利用できます。
"
