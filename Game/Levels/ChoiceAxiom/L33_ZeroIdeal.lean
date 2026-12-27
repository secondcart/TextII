import Game.Doc.Support
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 33
Title "零イデアルは真のイデアル"

Introduction "
第28問では、極大元を探す族に空集合が入っていました。可換環の真のイデアルを包含で並べるとき、いちばん小さい候補は何でしょうか。

`[CommRing R]` は単位元のある可換環、`[Nontrivial R]` は `0 ≠ 1` を保証します。ここでは 0 を含み、加法と環の任意の元による乗法で閉じ、1 を含まない集合を真のイデアルと呼びます。乗法に `-1` を使えば加法逆元も得られます。
"

/-- 零イデアルは真のイデアル。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  Hint "零の所属、加法、乗法、単位元の非所属の順に四つの目標を作ります。"
  Hint (hidden := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint "一点集合の所属を等号に読み替えます。"
  Hint (hidden := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "和を調べるため、二つの元とそれぞれの所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro a b ha hb`"
  intro a b ha hb
  Hint (strict := true) "最初の元の値は一点集合への所属から何と分かりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have ha0 : {a} = 0 := Set.mem_singleton_iff.mp {ha}`"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint (strict := true) "もう一方にも `Set.mem_singleton_iff.mp` を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hb0 : {b} = 0 := Set.mem_singleton_iff.mp {hb}`"
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  Hint "和についても、一点集合への所属を等号に直します。"
  Hint (hidden := true) "入力例　`apply Set.mem_singleton_iff.mpr`"
  apply Set.mem_singleton_iff.mpr
  Hint "二つの等式で書き換え、零を加える規則を使いましょう。"
  Hint (hidden := true) "入力例　`rw [{ha0}, {hb0}, add_zero]`"
  rw [ha0, hb0, add_zero]
  Hint "掛ける側は環の任意の元です。掛けられる側だけが零イデアルに入っています。"
  Hint (hidden := true) "入力例　`intro r a ha`"
  intro r a ha
  Hint (strict := true) "所属が分かっている元の値を確定します。"
  Hint (hidden := true) (strict := true) "入力例　`have ha0 : {a} = 0 := Set.mem_singleton_iff.mp {ha}`"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint "積について示すべき等式を取り出します。"
  Hint (hidden := true) "入力例　`apply Set.mem_singleton_iff.mpr`"
  apply Set.mem_singleton_iff.mpr
  Hint "右側の因子を書き換え、`mul_zero` を使います。"
  Hint (hidden := true) "入力例　`rw [{ha0}, mul_zero]`"
  rw [ha0, mul_zero]
  Hint "単位元もこの一点集合に入ると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h1`"
  intro h1
  Hint "所属から得られる等式は、環の非自明性とどう矛盾しますか。"
  Hint (hidden := true) "入力例　`exact one_ne_zero (Set.mem_singleton_iff.mp {h1})`"
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

NewDefinition TextII.ProperIdeal
NewTheorem add_zero MulZeroClass.mul_zero one_ne_zero TextII.zeroProperIdeal
DisabledTheorem TextII.zeroProperIdeal

Conclusion "
### 証明を振り返る
`{0}` は加法で閉じ、環のどの元を掛けても 0 に戻ります。最後に `1 ∉ {0}` を示すところで環の非自明性を使いました。`{0}` はすべての真のイデアルに含まれます。
"
