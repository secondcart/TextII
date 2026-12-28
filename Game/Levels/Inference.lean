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
「4 の倍数ならば偶数である」とき、偶数だと分かった数は必ず 4 の倍数でしょうか。

第3回で調べた含意を使って、どの前提からどの結論が導けるかを考えます。推論が正しければ証明を組み立て、正しくないと思ったら、前提がすべて真で結論が偽になる行を真理値表で探します。

第9・10問では同じ命題を、まずゴールからさかのぼり、次に仮定から出発して証明します。二つの道筋がどこで出会うか、比べてみましょう。

第14・16・21問には、クリア後に紙で考える課題があります。[第5回の解説](https://github.com/secondcart/TextII/blob/main/docs/world05.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 推論の向きを確かめる
`P → Q` が分かっているとき、`P` から `Q` を得る前件肯定と、`¬ Q` から `¬ P` を得る後件否定は正しい推論です。`Q` から `P` へ戻る後件肯定と、`¬ P` から `¬ Q` を導く前件否定には、どちらにも反例があります。最初の問いでは、偶数の 6 が 4 の倍数に当たらないことが決め手です。

### 場合分けの根拠を確かめる
第1・16問の `by_cases`、第5・19問の順方向では排中律を使いました。第4・6・7・13問では、すでにある仮定と否定の定義で進められます。第17問の `by_cases` は与えられた `[Decidable P]` を使うので、一般の排中律は要りません。

### 計算と証明を読み分ける
`Bool` では四通りの入力について値を計算し、`Prop` では任意の命題について両方向の含意を証明しました。次の第6回「集合と要素」では、元が集合に属するという命題に、ここまでの推論を使います。
"
