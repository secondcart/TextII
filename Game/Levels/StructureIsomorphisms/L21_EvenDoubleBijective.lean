import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 21
Title "例27.1：整数と偶数全体は同じ濃度"

Introduction "例27.1：整数と偶数全体は同じ濃度。定義と既習の定理を一つずつ使いましょう。"

/-- 例27.1：整数と偶数全体は同じ濃度。 -/
Statement : Function.Bijective TextII.evenDouble := by
  Hint "単射性と全射性を組み合わせます。"
  constructor
  Hint "既に証明した単射性です。"
  exact TextII.evenDoubleInj
  Hint "既に証明した全射性です。"
  exact TextII.evenDoubleSurj

NewTheorem TextII.evenDoubleSurj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
