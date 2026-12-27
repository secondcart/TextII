import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 20
Title "整数から偶数全体への全射性"

Introduction "
第19問の写像は偶数を一つも取りこぼさないでしょうか。偶数だという証明の中に、入力を探す手掛かりがあります。
"

/-- 整数から偶数全体への全射性。 -/
Statement : Function.Surjective TextII.evenDouble := by
  Hint "出力として任意の偶数を一つ受け取りましょう。"
  Hint (hidden := true) "入力例　`intro z`"
  intro z
  Hint (strict := true) "`.property` を分解して、偶数を表す倍率と等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {z}.property with ⟨n, hn⟩`"
  rcases z.property with ⟨n, hn⟩
  Hint "その等式から、どの整数を入力にすればよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint "部分型の元の等号を示すには、整数としての値を比べれば十分です。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "取り出した等式はどちら向きに使いますか。"
  Hint (hidden := true) "入力例　`exact {hn}.symm`"
  exact hn.symm

NewTheorem TextII.evenDoubleInj

Conclusion "
### 証明を振り返る
`z.val = 2 * n` を満たす `n` が原像です。第19問では等号から値を取り出し、ここでは `Subtype.ext` で値の等号から部分型の等号に戻しました。
"
