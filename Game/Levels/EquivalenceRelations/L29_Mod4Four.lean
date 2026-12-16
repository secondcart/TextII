import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 29
Title "同値類は四つの候補に限られる"

Introduction "
候補が四つで足りることを示します。まず余りに代表元を替え、次に余りの四通りを調べます。
"

/-- 同値類は四つの候補に限られる。 -/
Statement (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  Hint (strict := true) "まず、整数とその余りが合同だという事実を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hmod := TextII.mod4Remainder {n}`"
  have hmod := TextII.mod4Remainder n
  Hint (strict := true) "{n} と剰余の合同関係を同値類の等号へ変換します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := (TextII.classEqIff (TextII.modRelEquiv 4) _ _).mp {hmod}`"
  have heq := (TextII.classEqIff (TextII.modRelEquiv 4) _ _).mp hmod
  Hint (strict := true) "剰余が四通りのいずれかであることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hr := TextII.mod4RemainderCases {n}`"
  have hr := TextII.mod4RemainderCases n
  Hint (strict := true) "剰余の値で四つの場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hr} with h0 | h1 | h2 | h3`"
  rcases hr with h0 | h1 | h2 | h3
  Hint (strict := true) "剰余0の場合、最初の選言を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "{heq} の剰余を0へ書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h0}] at {heq}`"
  rw [h0] at heq
  Hint (strict := true) "目標は `TextII.class4 {n} = TextII.class4 0` です。得られた等号が目標です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq
  Hint (strict := true) "剰余1の場合、最初の候補を除きます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "二番目の候補を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "剰余を1へ書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h1}] at {heq}`"
  rw [h1] at heq
  Hint (strict := true) "仮定の中から、目標と同じ命題を探してください。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq
  Hint (strict := true) "剰余2の場合、最初の候補を除きます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "二番目の候補を除きます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "三番目の候補を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "剰余を2へ書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h2}] at {heq}`"
  rw [h2] at heq
  Hint (strict := true) "仮定の中から、目標と同じ命題を探してください。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq
  Hint (strict := true) "剰余3の場合、最初の候補を除きます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "二番目の候補を除きます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "四番目の候補を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "剰余を3へ書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h3}] at {heq}`"
  rw [h3] at heq
  Hint (strict := true) "仮定の中から、目標と同じ命題を探してください。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.mod4Remainder TextII.mod4RemainderCases

Conclusion "
### 紙の証明
n は余りと合同なので、同値類の代表元を n から n % 4 に替えられます。余りは 0, 1, 2, 3 のいずれかです。したがって任意の同値類が四つの候補に含まれます。
"
