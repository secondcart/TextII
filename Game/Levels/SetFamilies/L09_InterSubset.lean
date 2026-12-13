import Game.Topics.SetFamilies

World "SetFamilies"
Level 9
Title "共通部分は各集合に含まれる"

Introduction "前問とは逆向きの包含です。共通部分の任意の元を取ります。"

/-- 共通部分は各集合に含まれる。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  Hint "`intro x hx` で共通部分の元を取ります。"
  intro x hx
  Hint "`rw [Set.mem_iInter] at {hx}` で全称量化にします。"
  rw [Set.mem_iInter] at hx
  Hint "`exact {hx} {j}` で必要な所属条件を取り出します。"
  exact hx j

Conclusion "共通部分 ⊆ A j ⊆ 和集合です。ただし j が存在する場合の主張です。"
