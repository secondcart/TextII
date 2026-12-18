import Game.Levels.Inference.L01_Peirce
import Game.Levels.Inference.L02_BoolImplication
import Game.Levels.Inference.L03_NotTautology
import Game.Levels.Inference.L04_ImplicationConstructive
import Game.Levels.Inference.L05_DoubleNegation
import Game.Levels.Inference.L06_DeMorganAndDirection
import Game.Levels.Inference.L07_DeMorganOrReview
import Game.Levels.Inference.L08_IffAndReview
import Game.Levels.Inference.L09_ModusPonens
import Game.Levels.Inference.L10_ForwardReasoning
import Game.Levels.Inference.L11_KeepHypothesis
import Game.Levels.Inference.L12_PonensTautology
import Game.Levels.Inference.L13_ModusTollens
import Game.Levels.Inference.L14_AffirmingConsequent
import Game.Levels.Inference.L15_ConstructiveWitness
import Game.Levels.Inference.L16_ClassicalWitness
import Game.Levels.Inference.L17_DecidableExcludedMiddle
import Game.Levels.Inference.L18_TruthTableEquivalence
import Game.Levels.Inference.L19_PropEquivalenceReview
import Game.Levels.Inference.L20_PonensExercise
import Game.Levels.Inference.L21_DenyingAntecedent

World "Inference"
Title "第5回　恒真式と推論"
Introduction "
### 第5回：恒真式と推論
「4 の倍数ならば偶数である」という事実を知っているとします。ある数が偶数だと分かったとき、その数は 4 の倍数だといえるでしょうか。前提と結論の向きを確かめながら、正しい推論と反例のある推論を見分けましょう。

- 第1〜3問で、恒真式の証明と真理値表による反例探しを練習します。
- 第4〜8問で、与えられた選言を分ける場合と、排中律で場合を分ける場合を比べます。
- 第9〜14問で、前件肯定と後件否定を学び、後件肯定を反例で調べます。
- 第15〜17問で、証人の選び方と、場合分けの根拠を考えます。
- 第18〜21問で、`Bool` と `Prop` を比較し、二つの含意をつなぐ推論と前件否定を調べます。

第9・10問では同じ命題を、まずゴールからさかのぼり、次に仮定から出発して証明します。第14・16・21問の最後には紙で考える課題があります。
"
Conclusion "
### 推論の向きを確かめる
`P → Q` が分かっているとき、`P` から `Q` を得る前件肯定と、`¬ Q` から `¬ P` を得る後件否定は正しい推論です。`Q` から `P` へ戻る後件肯定と、`¬ P` から `¬ Q` を導く前件否定には、どちらにも反例があります。最初の問いでは、偶数の 6 が 4 の倍数に当たらないことが決め手です。

### 場合分けの根拠を確かめる
第1・16問の `by_cases`、第5・19問の順方向では排中律を使いました。第4・6・7・13問では、すでにある仮定と否定の定義で進められます。第17問の `by_cases` は与えられた `[Decidable P]` を使うので、一般の排中律は要りません。

### 計算と証明を読み分ける
`Bool` では四通りの入力について値を計算し、`Prop` では任意の命題について両方向の含意を証明しました。次の第6回「集合と要素」では、元が集合に属するという命題に、ここまでの推論を使います。
"
