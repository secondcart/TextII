import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 20
Title "整数から偶数全体への全射性"

Introduction "整数から偶数全体への全射性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数から偶数全体への全射性。 -/
Statement : Function.Surjective TextII.evenDouble := by
  Hint "任意の偶数を取ります。"
  intro z
  Hint "偶数であることの証人を取り出します。"
  rcases z.property with ⟨n, hn⟩
  Hint "その整数を原像として選びます。"
  refine ⟨n, ?_⟩
  Hint "部分型の等号を値の等号に帰着させます。"
  apply Subtype.ext
  Hint "写像の定義を展開します。"
  change 2 * n = z.val
  Hint "証人の性質の等号を反転します。"
  exact hn.symm

NewTheorem TextII.evenDoubleInj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
