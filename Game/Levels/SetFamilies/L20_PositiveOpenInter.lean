import Game.Topics.SetFamilies

World "SetFamilies"
Level 20
Title "例8.1後半：正の開区間の共通部分は空"

Introduction "B_n = (0,1/n) はそれぞれ空ではありませんが、共通部分は空です。0 は最初からどの区間にも属しません。正の x に対して x より小さい半径を選ぶと矛盾します。"

/-- 例8.1後半：正の開区間の共通部分は空。表示された命題を証明してください。 -/
Statement : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`rw [Set.mem_iInter]` で全称量化にします。"
  rw [Set.mem_iInter]
  Hint "`change (∀ n, x ∈ TextII.positiveOpen n) ↔ False` で空集合を展開します。"
  change (∀ n, x ∈ TextII.positiveOpen n) ↔ False
  Hint "`constructor` で両方向を証明します。"
  constructor
  Hint "`intro hall` で全区間への所属を仮定します。"
  intro hall
  Hint "`rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩` で一つの正の添字を得ます。"
  rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩
  Hint "`have h1 := hall k` でその区間への所属を得ます。"
  have h1 := hall k
  Hint "`change 0 < x ∧ x < TextII.radius k at h1` で x の正性を得ます。"
  change 0 < x ∧ x < TextII.radius k at h1
  Hint "`rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩` で x より半径が小さい添字を選びます。"
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  Hint "`have hx := hall n` でその区間への所属を得ます。"
  have hx := hall n
  Hint "`change 0 < x ∧ x < TextII.radius n at hx` で区間の条件を展開します。"
  change 0 < x ∧ x < TextII.radius n at hx
  Hint "`linarith [hx.2]` で半径と x の大小に矛盾します。"
  linarith [hx.2]
  Hint "逆方向です。`intro hf`。"
  intro hf
  Hint "`exact False.elim {hf}` を使います。"
  exact False.elim hf

NewDefinition TextII.positiveOpen
NewTheorem TextII.centeredOpenInter

Conclusion "共通部分は縮んでいく先の点ではなく、すべての集合に実際に属する元を集めたものです。"
