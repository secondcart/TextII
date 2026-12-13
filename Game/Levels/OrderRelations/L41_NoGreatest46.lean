import Game.Topics.OrderRelations

World "OrderRelations"
Level 41
Title "演習12.5-C：最大元は存在しない"

Introduction "個別の計算ではなく一般定理を再利用します。最大元、上限、半順序のつながりを確認しましょう。"

/-- 演習12.5-C：最大元は存在しない。表示された命題を証明してください。 -/
Statement : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  Hint "最大元が存在すると仮定します。"
  intro h
  Hint "最大元とその証明を取り出します。"
  rcases h with ⟨m, hm⟩
  Hint "最大元なら上限です。"
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  Hint "半順序で上限は一意なので m は12です。"
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  Hint "最大元を12に置き換えます。"
  subst m
  Hint "最大元の所属と12の非所属が矛盾します。"
  exact TextII.p12NotMem hm.1

NewTheorem TextII.p12NotMem

Conclusion "順序関係の総仕上げです。次は写像を学びます。"
