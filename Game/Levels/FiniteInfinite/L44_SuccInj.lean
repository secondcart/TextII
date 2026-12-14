import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 44
Title "補充：自然数の後続写像は単射"

Introduction "無限集合で有限集合の性質が失敗する例を扱います。Nat.succ n は n+1 です。"

/-- 補充：自然数の後続写像は単射。 -/
Statement : Function.Injective Nat.succ := by
  Hint "入力と出力の等号を導入します。"
  intro a b hab
  Hint "後続の等号から元の自然数の等号を導きます。"
  omega


Conclusion "自然数の後続写像は単射です。"
