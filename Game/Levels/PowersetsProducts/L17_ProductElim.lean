import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 17
Title "直積から第一成分の所属を取り出す"

Introduction "p は順序対、hp は直積への所属の証明です。二種類の .1 の意味を意識します。"

/-- 直積から第一成分の所属を取り出す。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  Hint "仮定 hp を二成分の所属の連言に展開します。"
  change p.1 ∈ A ∧ p.2 ∈ B at hp
  Hint "hp.1 は連言の第一の証明であり、p.1 ∈ A を与えます。"
  exact hp.1

Conclusion "p.1 は対象、hp.1 は命題の証明です。"
