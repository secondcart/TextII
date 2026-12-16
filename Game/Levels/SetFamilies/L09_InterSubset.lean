import Game.Topics.SetFamilies

World "SetFamilies"
Level 9
Title "共通部分は各集合に含まれる"

Introduction "前問とは逆向きの包含です。共通部分の任意の元を取ります。"

/-- 共通部分は各集合に含まれる。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で共通部分の元を取ります。"
  intro x hx
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iInter] at {hx}` で全称量化にします。"
  rw [Set.mem_iInter] at hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx} {j}` で必要な所属条件を取り出します。"
  exact hx j

Conclusion "共通部分 ⊆ A j ⊆ 和集合です。ただし j が存在する場合の主張です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 Lean：`intro x hx`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iInter] at hx`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact hx j`"
