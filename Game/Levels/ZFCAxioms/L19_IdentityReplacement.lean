import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 19
Title "置換公理図式：恒等対応の値全体"

Introduction "置換は入力ごとに一意な出力を集める原理です。異なる入力が同じ出力を取っても構いません。恒等対応は置換の仮定の使い方を学ぶための例です。"

/-- 置換公理図式：恒等対応の値全体。 -/
Statement {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  Hint (strict := true) "各入力の値が一意に存在することを準備します。"
  Hint (hidden := true) "入力例：`have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A`。変数名は画面に合わせてください。"
  have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A
  Hint "置換の仮定から値全体 B を得ます。"
  Hint (hidden := true) "入力例：`rcases hRep A h with ⟨B, hB⟩`。変数名は画面に合わせてください。"
  rcases hRep A h with ⟨B, hB⟩
  Hint "B を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨B, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨B, ?_⟩
  Hint "任意の対象 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "所属の同値を二方向で示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "B に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "A に属する入力 x と対応条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases (hB y).mp hy with ⟨x, hx, hyx⟩`。変数名は画面に合わせてください。"
  rcases (hB y).mp hy with ⟨x, hx, hyx⟩
  Hint "y を x に書き換えます。"
  Hint (hidden := true) "入力例：`rw [hyx]`。変数名は画面に合わせてください。"
  rw [hyx]
  Hint "x の A への所属を使います。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "逆方向では A に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "入力 y 自身を証人として B への所属を得ます。"
  Hint (hidden := true) "入力例：`exact (hB y).mpr ⟨y, hy, rfl⟩`。変数名は画面に合わせてください。"
  exact (hB y).mpr ⟨y, hy, rfl⟩

NewDefinition TextII.ReplacementFor
NewTheorem TextII.identityUniqueOn

Conclusion "置換公理図式：恒等対応の値全体を証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 各入力の値が一意に存在することを準備します。 Lean：`have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A`\n2. 仮定を分解し、必要な証人や条件を取り出す。 置換の仮定から値全体 B を得ます。 Lean：`rcases hRep A h with ⟨B, hB⟩`\n3. 現在のゴールに対応する証明操作を行う。 B を証人とします。 Lean：`refine ⟨B, ?_⟩`\n4. 仮定を置くか、任意の対象を固定する。 任意の対象 y を取ります。 Lean：`intro y`\n5. 結論を構成する条件を個別に示す。 所属の同値を二方向で示します。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 B に属すると仮定します。 Lean：`intro hy`\n7. 仮定を分解し、必要な証人や条件を取り出す。 A に属する入力 x と対応条件を取り出します。 Lean：`rcases (hB y).mp hy with ⟨x, hx, hyx⟩`\n8. 等式または同値を用いて書き換える。 y を x に書き換えます。 Lean：`rw [hyx]`\n9. 得られた証明を現在の結論に適用する。 x の A への所属を使います。 Lean：`exact hx`\n10. 仮定を置くか、任意の対象を固定する。 逆方向では A に属すると仮定します。 Lean：`intro hy`\n11. 得られた証明を現在の結論に適用する。 入力 y 自身を証人として B への所属を得ます。 Lean：`exact (hB y).mpr ⟨y, hy, rfl⟩`"
