import Game.Topics.OrderRelations

World "OrderRelations"
Level 41
Title "演習12.5-C：最大元は存在しない"

Introduction "個別の計算ではなく一般定理を再利用します。最大元、上限、半順序のつながりを確認しましょう。"

/-- 演習12.5-C：最大元は存在しない。表示された命題を証明してください。 -/
Statement : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  Hint "最大元が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "最大元とその証明を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨m, hm⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨m, hm⟩
  Hint (strict := true) "最大元なら上限です。"
  Hint (hidden := true) "入力例：`have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm`。変数名は画面に合わせてください。"
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  Hint (strict := true) "半順序で上限は一意なので m は12です。"
  Hint (hidden := true) "入力例：`have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46`。変数名は画面に合わせてください。"
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  Hint "最大元を12に置き換えます。"
  Hint (hidden := true) "入力例：`subst m`。変数名は画面に合わせてください。"
  subst m
  Hint "最大元の所属と12の非所属が矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.p12NotMem hm.1`。変数名は画面に合わせてください。"
  exact TextII.p12NotMem hm.1

NewTheorem TextII.p12NotMem

Conclusion "順序関係の総仕上げです。次は写像を学びます。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 最大元が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 最大元とその証明を取り出します。 Lean：`rcases h with ⟨m, hm⟩`\n3. 後で利用する中間結果を証明する。 最大元なら上限です。 Lean：`have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm`\n4. 後で利用する中間結果を証明する。 半順序で上限は一意なので m は12です。 Lean：`have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46`\n5. 等しい対象を置き換える。 最大元を12に置き換えます。 Lean：`subst m`\n6. 得られた証明を現在の結論に適用する。 最大元の所属と12の非所属が矛盾します。 Lean：`exact TextII.p12NotMem hm.1`"
