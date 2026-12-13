import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 18
Title "直積と存在量化"

Introduction "直積の元 z は A の元 a と B の元 b から作られた順序対である、と表現できます。"

/-- 直積と存在量化。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  Hint "所属条件と存在量化の同値を両方向に示します。"
  constructor
  Hint "z が直積に属すると仮定します。"
  intro hz
  Hint "順序対 z 自体を成分 a と b に分解します。"
  rcases z with ⟨a, b⟩
  Hint "直積への所属を連言として展開します。"
  change a ∈ A ∧ b ∈ B at hz
  Hint "a とその所属、b とその所属、順序対の等号を順に与えます。"
  exact ⟨a, hz.1, b, hz.2, rfl⟩
  Hint "逆方向では二つの元の存在と等号が仮定です。"
  intro h
  Hint "存在量化と連言を分解して成分と所属の証明を取り出します。"
  rcases h with ⟨a, ha, b, hb, heq⟩
  Hint "z を順序対 (a, b) に置き換えます。"
  subst z
  Hint "二つの所属条件を組み立てます。"
  exact ⟨ha, hb⟩

Conclusion "順序対そのものにも rcases を使うことができます。"
