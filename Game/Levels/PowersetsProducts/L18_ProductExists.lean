import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 18
Title "直積と存在量化"

Introduction "直積の元 z は A の元 a と B の元 b から作られた順序対である、と表現できます。"

/-- 直積と存在量化。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  Hint "所属条件と存在量化の同値を両方向に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "z が直積に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hz`。変数名は画面に合わせてください。"
  intro hz
  Hint "順序対 z 自体を成分 a と b に分解します。"
  Hint (hidden := true) "入力例：`rcases z with ⟨a, b⟩`。変数名は画面に合わせてください。"
  rcases z with ⟨a, b⟩
  Hint "直積への所属を連言として展開します。"
  Hint (hidden := true) "入力例：`change a ∈ A ∧ b ∈ B at hz`。変数名は画面に合わせてください。"
  change a ∈ A ∧ b ∈ B at hz
  Hint "a とその所属、b とその所属、順序対の等号を順に与えます。"
  Hint (hidden := true) "入力例：`exact ⟨a, hz.1, b, hz.2, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨a, hz.1, b, hz.2, rfl⟩
  Hint "逆方向では二つの元の存在と等号が仮定です。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "存在量化と連言を分解して成分と所属の証明を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨a, ha, b, hb, heq⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨a, ha, b, hb, heq⟩
  Hint "z を順序対 (a, b) に置き換えます。"
  Hint (hidden := true) "入力例：`subst z`。変数名は画面に合わせてください。"
  subst z
  Hint "二つの所属条件を組み立てます。"
  Hint (hidden := true) "入力例：`exact ⟨ha, hb⟩`。変数名は画面に合わせてください。"
  exact ⟨ha, hb⟩

Conclusion "順序対そのものにも rcases を使うことができます。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 所属条件と存在量化の同値を両方向に示します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 z が直積に属すると仮定します。 Lean：`intro hz`\n3. 仮定を分解し、必要な証人や条件を取り出す。 順序対 z 自体を成分 a と b に分解します。 Lean：`rcases z with ⟨a, b⟩`\n4. 定義上等しい具体的な式に読み替える。 直積への所属を連言として展開します。 Lean：`change a ∈ A ∧ b ∈ B at hz`\n5. 得られた証明を現在の結論に適用する。 a とその所属、b とその所属、順序対の等号を順に与えます。 Lean：`exact ⟨a, hz.1, b, hz.2, rfl⟩`\n6. 仮定を置くか、任意の対象を固定する。 逆方向では二つの元の存在と等号が仮定です。 Lean：`intro h`\n7. 仮定を分解し、必要な証人や条件を取り出す。 存在量化と連言を分解して成分と所属の証明を取り出します。 Lean：`rcases h with ⟨a, ha, b, hb, heq⟩`\n8. 等しい対象を置き換える。 z を順序対 (a, b) に置き換えます。 Lean：`subst z`\n9. 得られた証明を現在の結論に適用する。 二つの所属条件を組み立てます。 Lean：`exact ⟨ha, hb⟩`"
