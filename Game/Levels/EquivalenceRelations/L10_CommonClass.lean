import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 10
Title "命題11.4(1)：共通の元を持つ同値類は一致"

Introduction "共通の元 x の存在を仮定します。対称性と推移性で a と b の関係を得てから外延性を使います。共通部分が空でないという教科書の仮定とは古典論理の下で同値です。"

/-- 命題11.4(1)：共通の元を持つ同値類は一致。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  Hint "共通の元 x と二つの所属条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases hc with ⟨x, hxa, hxb⟩`。変数名は画面に合わせてください。"
  rcases hc with ⟨x, hxa, hxb⟩
  Hint "一つ目の所属を関係に変えます。"
  Hint (hidden := true) "入力例：`change R x a at hxa`。変数名は画面に合わせてください。"
  change R x a at hxa
  Hint "二つ目の所属を関係に変えます。"
  Hint (hidden := true) "入力例：`change R x b at hxb`。変数名は画面に合わせてください。"
  change R x b at hxb
  Hint (strict := true) "対称性で x から a への関係を逆にします。"
  Hint (hidden := true) "入力例：`have hax : R a x := h.symm hxa`。変数名は画面に合わせてください。"
  have hax : R a x := h.symm hxa
  Hint (strict := true) "a から x、x から b を推移性でつなぎます。"
  Hint (hidden := true) "入力例：`have hab : R a b := h.trans hax hxb`。変数名は画面に合わせてください。"
  have hab : R a b := h.trans hax hxb
  Hint "外延性を一段適用して集合の等号を所属の同値に変えます。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "両側の所属を関係に翻訳します。"
  Hint (hidden := true) "入力例：`change R y a ↔ R y b`。変数名は画面に合わせてください。"
  change R y a ↔ R y b
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "y と a の関係を仮定します。"
  Hint (hidden := true) "入力例：`intro hya`。変数名は画面に合わせてください。"
  intro hya
  Hint "y から a、a から b をつなぎます。"
  Hint (hidden := true) "入力例：`exact h.trans hya hab`。変数名は画面に合わせてください。"
  exact h.trans hya hab
  Hint "逆方向では y と b の関係を仮定します。"
  Hint (hidden := true) "入力例：`intro hyb`。変数名は画面に合わせてください。"
  intro hyb
  Hint "y から b、b から a をつなぎます。"
  Hint (hidden := true) "入力例：`exact h.trans hyb (h.symm hab)`。変数名は画面に合わせてください。"
  exact h.trans hyb (h.symm hab)


Conclusion "同値類は完全に一致するか、交わらないかのどちらかです。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 共通の元 x と二つの所属条件を取り出します。 Lean：`rcases hc with ⟨x, hxa, hxb⟩`\n2. 定義上等しい具体的な式に読み替える。 一つ目の所属を関係に変えます。 Lean：`change R x a at hxa`\n3. 定義上等しい具体的な式に読み替える。 二つ目の所属を関係に変えます。 Lean：`change R x b at hxb`\n4. 後で利用する中間結果を証明する。 対称性で x から a への関係を逆にします。 Lean：`have hax : R a x := h.symm hxa`\n5. 後で利用する中間結果を証明する。 a から x、x から b を推移性でつなぎます。 Lean：`have hab : R a b := h.trans hax hxb`\n6. 結論を導く定理の前提を新たな目標とする。 外延性を一段適用して集合の等号を所属の同値に変えます。 Lean：`apply Set.ext`\n7. 仮定を置くか、任意の対象を固定する。 任意の元 y を取ります。 Lean：`intro y`\n8. 定義上等しい具体的な式に読み替える。 両側の所属を関係に翻訳します。 Lean：`change R y a ↔ R y b`\n9. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n10. 仮定を置くか、任意の対象を固定する。 y と a の関係を仮定します。 Lean：`intro hya`\n11. 得られた証明を現在の結論に適用する。 y から a、a から b をつなぎます。 Lean：`exact h.trans hya hab`\n12. 仮定を置くか、任意の対象を固定する。 逆方向では y と b の関係を仮定します。 Lean：`intro hyb`\n13. 得られた証明を現在の結論に適用する。 y から b、b から a をつなぎます。 Lean：`exact h.trans hyb (h.symm hab)`"
