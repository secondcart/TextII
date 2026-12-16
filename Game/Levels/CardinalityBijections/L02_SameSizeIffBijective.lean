import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 2
Title "全単射の存在と全単射性"

Introduction "Equiv は写像と逆写像を持つ構造です。Nonempty はそのような構造が存在することを主張します。"

/-- 全単射の存在と全単射性。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "全単射の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "存在する Equiv を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "e とその全単射性を証人として渡します。"
  Hint (hidden := true) "入力例：`exact ⟨e, e.bijective⟩`。変数名は画面に合わせてください。"
  exact ⟨e, e.bijective⟩
  Hint "逆方向では全単射である写像の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "写像と全単射性の証明を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨f, hf⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨f, hf⟩
  Hint "第17回で学んだ Equiv.ofBijective で構造を作ります。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.ofBijective f hf⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.ofBijective f hf⟩

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 全単射の存在を仮定します。 Lean：`intro h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 存在する Equiv を取り出します。 Lean：`rcases h with ⟨e⟩`\n4. 得られた証明を現在の結論に適用する。 e とその全単射性を証人として渡します。 Lean：`exact ⟨e, e.bijective⟩`\n5. 仮定を置くか、任意の対象を固定する。 逆方向では全単射である写像の存在を仮定します。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 写像と全単射性の証明を取り出します。 Lean：`rcases h with ⟨f, hf⟩`\n7. 得られた証明を現在の結論に適用する。 第17回で学んだ Equiv.ofBijective で構造を作ります。 Lean：`exact ⟨Equiv.ofBijective f hf⟩`"
