import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 36
Title "正の自然数全体の無限性"

Introduction "
第32問の全単射性と第34問の真部分集合の証明から、第35問をどう使えますか。`Function.Bijective f` は f が全単射であるという命題です。証明 `hf : Function.Bijective f` から逆写像をそのまま取り出すことはできません。`Equiv.ofBijective f hf` を使うと、逆写像を備えた対応が得られます。
"

/-- 正の自然数全体の無限性。 -/
Statement : Infinite TextII.PosNat := by
  Hint "第35問を使います。正の自然数全体と対応させる部分集合は何でしたか。"
  Hint (hidden := true) "入力例　`apply TextII.dedekindInfinite TextII.positiveEvens`"
  apply TextII.dedekindInfinite TextII.positiveEvens
  Hint "第34問で、その部分集合が全体とは異なることを示しました。"
  Hint (hidden := true) "入力例　`exact TextII.evensProper`"
  exact TextII.evensProper
  Hint "第32問の全単射性を、逆写像を備えた対応に変えましょう。"
  Hint (hidden := true) "入力例　`exact Equiv.ofBijective TextII.doubleToEvens TextII.doubleToEvensBijective`"
  exact Equiv.ofBijective TextII.doubleToEvens TextII.doubleToEvensBijective

NewDefinition Equiv.ofBijective
NewTheorem TextII.dedekindInfinite

Conclusion "
### 証明を振り返る
2 倍写像は正の自然数全体から、その真部分集合である正の偶数全体への全単射です。したがって正の自然数全体は Dedekind 無限であり、第35問から無限です。

紙では正の偶数を半分にする逆写像を直接書けます。今回の Lean の解答は、全単射性の証明から `Equiv.ofBijective` が古典的選択で逆写像を作る方法を使いました。

### 紙で考える課題
ヒルベルトのホテルには 0、1、2、… と番号の付いた部屋があり、満室です。全員に一つ先の部屋へ移ってもらうと、新しい客をどこに案内できますか。この移動の行き先を集合で表し、逆写像を書いて、自然数全体が Dedekind 無限であることを説明してください。
"
