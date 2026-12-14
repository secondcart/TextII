import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 45
Title "総仕上げ：自然数の後続写像は全射でない"

Introduction "自然数全体では単射だからといって全射であるとは限りません。0に到達できないことを示します。"

/-- 総仕上げ：自然数の後続写像は全射でない。 -/
Statement : ¬ Function.Surjective Nat.succ := by
  Hint "全射と仮定します。"
  intro h
  Hint "0に到達する入力を取り出します。"
  rcases h 0 with ⟨a, ha⟩
  Hint "後続が0になることはありません。"
  omega

NewTheorem TextII.succInjective

NewTheorem TextII.succNotSurjective

Conclusion "有限性という仮定の重要性が分かりました。"
