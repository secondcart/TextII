import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 33
Title "正の自然数から整数への順序保存全射はない"

Introduction "
第32問の行き先を整数全体にしてみましょう。最小元の像より小さい整数を作れますか。
"

/-- 正の自然数から整数への順序保存全射はない。 -/
Statement (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  Hint (strict := true) "第31・32問を組み合わせ、最小元の像と、それより小さい整数を比べましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.monotoneImageLeast {f} {hm} {hs} TextII.posOne TextII.posOneLeast ({f} TextII.posOne - 1)`"
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  Hint "得られた不等式が整数では成り立たないことを確かめます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.monotoneImageLeast

Conclusion "
### 紙の証明
順序を保つ全射 `f` があれば、正の自然数の最小元 1 の像は整数全体の最小元です。ところが整数 `f 1 - 1` は `f 1` より小さいので、矛盾します。
"
