import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 30
Title "例17.7：正の偶数への写像は単射"

Introduction "二重の部分型の値を取り出し、自然数の二倍の等号から入力の等号を示します。"

/-- 例17.7：正の偶数への写像は単射。 -/
Statement : Function.Injective TextII.doubleToEvens := by
  Hint "二つの入力と出力の等号を取ります。"
  intro a b hab
  Hint "等号の両辺から元の自然数を取り出します。"
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  Hint "正の自然数の等号を通常の自然数の等号に帰着します。"
  apply Subtype.ext
  Hint "値の等号を明示します。"
  change a.val = b.val
  Hint "二倍の等号から元の値の等号が従います。"
  omega


Conclusion "二倍しても入力の区別は失われません。"
