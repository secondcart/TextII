import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 17
Title "直積から第一成分の所属を取り出す"

Introduction "p は順序対、hp は直積への所属の証明です。二種類の .1 の意味を意識します。"

/-- 直積から第一成分の所属を取り出す。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  Hint "仮定 hp を二成分の所属の連言に展開します。"
  Hint (hidden := true) "入力例：`change p.1 ∈ A ∧ p.2 ∈ B at hp`。変数名は画面に合わせてください。"
  change p.1 ∈ A ∧ p.2 ∈ B at hp
  Hint "hp.1 は連言の第一の証明であり、p.1 ∈ A を与えます。"
  Hint (hidden := true) "入力例：`exact hp.1`。変数名は画面に合わせてください。"
  exact hp.1

Conclusion "p.1 は対象、hp.1 は命題の証明です。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 仮定 hp を二成分の所属の連言に展開します。 Lean：`change p.1 ∈ A ∧ p.2 ∈ B at hp`\n2. 得られた証明を現在の結論に適用する。 hp.1 は連言の第一の証明であり、p.1 ∈ A を与えます。 Lean：`exact hp.1`"
