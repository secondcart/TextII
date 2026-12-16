import Game.Topics.OrderRelations

World "OrderRelations"
Level 20
Title "下限の一意性"

Introduction "下限は下界全体の最大元です。上限の双対を証明します。"

/-- 下限の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  Hint (strict := true) "s は下界なので最大下界 t 以下です。"
  Hint (hidden := true) "入力例：`have hst : R s t := ht.2 s hs.1`。変数名は画面に合わせてください。"
  have hst : R s t := ht.2 s hs.1
  Hint (strict := true) "逆方向も下限の最大性を使います。"
  Hint (hidden := true) "入力例：`have hts : R t s := hs.2 t ht.1`。変数名は画面に合わせてください。"
  have hts : R t s := hs.2 t ht.1
  Hint "反対称性から等号を得ます。"
  Hint (hidden := true) "入力例：`exact hR.2.1 s t hst hts`。変数名は画面に合わせてください。"
  exact hR.2.1 s t hst hts

NewDefinition TextII.Lower TextII.InfIn
NewTheorem TextII.supUnique

Conclusion "上限と下限のどちらも存在すれば一意です。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 s は下界なので最大下界 t 以下です。 Lean：`have hst : R s t := ht.2 s hs.1`\n2. 後で利用する中間結果を証明する。 逆方向も下限の最大性を使います。 Lean：`have hts : R t s := hs.2 t ht.1`\n3. 得られた証明を現在の結論に適用する。 反対称性から等号を得ます。 Lean：`exact hR.2.1 s t hst hts`"
