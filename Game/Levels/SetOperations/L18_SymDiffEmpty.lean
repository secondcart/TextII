import Game.Topics.SetOperations

World "SetOperations"
Level 18
Title "対称差が空集合であるための必要十分条件"

Introduction "対称差が空なら、A だけに属する元も B だけに属する元もありません。順方向では背理法で所属を示し、逆方向では等しい集合の差が空であることを示します。"

/-- 対称差が空集合であるための必要十分条件。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  Hint "`classical` で任意の所属命題について背理法を使う準備をします。"
  classical
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "順方向です。`intro h`。"
  intro h
  Hint "`ext x` で集合の外延性を使います。"
  ext x
  Hint "`constructor` で所属条件の同値を二方向に分けます。"
  constructor
  Hint "`intro ha` で A に属すると仮定します。"
  intro ha
  Hint "`by_contra hnb` で B に属さないと仮定します。"
  by_contra hnb
  Hint "`have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨{ha}, {hnb}⟩` で対称差の元を作ります。"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  Hint "`rw [{h}] at {hx}` で対称差を空集合に置き換えます。"
  rw [h] at hx
  Hint "`change False at {hx}` で空集合への所属を展開します。"
  change False at hx
  Hint "`exact {hx}` で矛盾を得ます。"
  exact hx
  Hint "もう一方の含意です。`intro hb`。"
  intro hb
  Hint "`by_contra hna` で A に属さないと仮定します。"
  by_contra hna
  Hint "`have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨{hb}, {hna}⟩` で対称差への所属を得ます。"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  Hint "`rw [{h}] at {hx}` で空集合に置き換えます。"
  rw [h] at hx
  Hint "`change False at {hx}` で定義を展開します。"
  change False at hx
  Hint "`exact {hx}` で矛盾を得ます。"
  exact hx
  Hint "逆方向です。`intro h` で A = B を仮定します。"
  intro h
  Hint "`subst B` で B を A に置き換えます。"
  subst B
  Hint "`ext x` で所属の同値を示します。"
  ext x
  Hint "`change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False` と展開します。"
  change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "`intro hx` で対称差に属すると仮定します。"
  intro hx
  Hint "`rcases {hx} with ⟨ha, hna⟩ | ⟨ha, hna⟩` で場合分けします。"
  rcases hx with ⟨ha, hna⟩ | ⟨ha, hna⟩
  Hint "`exact {hna} {ha}` で矛盾します。"
  exact hna ha
  Hint "もう一方も `exact {hna} {ha}`。"
  exact hna ha
  Hint "残る方向では `intro hf` で False を仮定します。"
  intro hf
  Hint "`exact False.elim {hf}` で矛盾から結論を得ます。"
  exact False.elim hf

Conclusion "対称差は二つの集合のずれを表します。rw は等号を根拠に書き換え、change は定義上同じ式に変えます。"
