import Game.Topics.OrderRelations

World "OrderRelations"
Level 9
Title "最大元なら極大元"

Introduction "極大元は自分より真に大きい元がない元です。最大元の条件より弱い条件です。"

/-- 最大元なら極大元。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  Hint "最大元の所属を極大元の所属に使います。"
  Hint (hidden := true) "入力例：`refine ⟨hm.1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨hm.1, ?_⟩
  Hint "m より真に大きい元があると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "元 b と所属・順序・非等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨b, hb, hmb, hne⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨b, hb, hmb, hne⟩
  Hint (strict := true) "最大元の定義から b は m 以下です。"
  Hint (hidden := true) "入力例：`have hbm : R b m := hm.2 b hb`。変数名は画面に合わせてください。"
  have hbm : R b m := hm.2 b hb
  Hint "反対称性による等号が非等号と矛盾します。"
  Hint (hidden := true) "入力例：`exact hne (hR.2.1 m b hmb hbm)`。変数名は画面に合わせてください。"
  exact hne (hR.2.1 m b hmb hbm)

NewDefinition TextII.MaximalIn
NewTheorem TextII.leastUnique

Conclusion "最大元なら必ず極大元です。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 最大元の所属を極大元の所属に使います。 Lean：`refine ⟨hm.1, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 m より真に大きい元があると仮定します。 Lean：`intro h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 元 b と所属・順序・非等号を取り出します。 Lean：`rcases h with ⟨b, hb, hmb, hne⟩`\n4. 後で利用する中間結果を証明する。 最大元の定義から b は m 以下です。 Lean：`have hbm : R b m := hm.2 b hb`\n5. 得られた証明を現在の結論に適用する。 反対称性による等号が非等号と矛盾します。 Lean：`exact hne (hR.2.1 m b hmb hbm)`"
