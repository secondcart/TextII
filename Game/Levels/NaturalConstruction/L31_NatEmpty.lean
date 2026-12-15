import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 31
Title "教材用モデル：0には元がない"

Introduction "natMem は既存の自然数の大小関係です。自然数を集合論から構成したモデルそのものではありません。"

/-- 教材用モデル：0には元がない。 -/
Statement : TextII.EmptySpec TextII.natMem 0 := by
  Hint "0の元があると仮定します。"
  intro x hx
  Hint "教材用の所属を通常の大小関係に直します。"
  change x < 0 at hx
  Hint "自然数は0未満になりません。"
  omega

NewDefinition TextII.natMem
NewTheorem TextII.positiveInductionSet

Conclusion "教材用モデル：0には元がないを証明できました。"
