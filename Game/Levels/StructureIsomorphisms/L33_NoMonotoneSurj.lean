import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 33
Title "演習27.2(4)：正の自然数から整数への順序保存全射はない"

Introduction "演習27.2(4)：正の自然数から整数への順序保存全射はない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習27.2(4)：正の自然数から整数への順序保存全射はない。 -/
Statement (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  Hint "1の像より1小さい整数を考えます。最小元の像の性質を適用します。"
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  Hint "整数が自分自身より1小さい整数以下であることは矛盾です。"
  omega

NewTheorem TextII.monotoneImageLeast

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
