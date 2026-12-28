import Game.Levels.BasicExercises.L01_ReviewInterDiff
import Game.Levels.BasicExercises.L02_ReviewRealNoMaximum
import Game.Levels.BasicExercises.L03_ReviewSmallerPositive
import Game.Levels.BasicExercises.L04_ReviewRationalSquareLogical
import Game.Levels.BasicExercises.L05_ReviewImageInterOfInj
import Game.Levels.BasicExercises.L06_InjOfImageInter
import Game.Levels.BasicExercises.L07_ImageInterIffInjective
import Game.Levels.BasicExercises.L08_ReviewImagePreimageSubset
import Game.Levels.BasicExercises.L09_ReviewImagePreimageOfSurj
import Game.Levels.BasicExercises.L10_SurjOfImagePreimage
import Game.Levels.BasicExercises.L11_ImagePreimageIffSurjective
import Game.Levels.BasicExercises.L12_ReviewClassEqIff
import Game.Levels.BasicExercises.L13_ParityValuePos
import Game.Levels.BasicExercises.L14_ParityMapValues
import Game.Levels.BasicExercises.L15_ParityValueInj
import Game.Levels.BasicExercises.L16_ParityInj
import Game.Levels.BasicExercises.L17_ParityEvenPreimage
import Game.Levels.BasicExercises.L18_ParityOddPreimage
import Game.Levels.BasicExercises.L19_ParitySurj
import Game.Levels.BasicExercises.L20_ParityBijective
import Game.Levels.BasicExercises.L21_FixedLengthFinite
import Game.Levels.BasicExercises.L22_BinaryWordsCountable
import Game.Levels.BasicExercises.L23_BinaryCodeExample
import Game.Levels.BasicExercises.L24_BinaryCodeConsPos
import Game.Levels.BasicExercises.L25_BinaryCodeConsEq
import Game.Levels.BasicExercises.L26_BinaryCodeNil
import Game.Levels.BasicExercises.L27_BinaryCodeStep
import Game.Levels.BasicExercises.L28_BinaryCodeInj
import Game.Levels.BasicExercises.L29_BinaryListsCountable
import Game.Levels.BasicExercises.L30_FiniteInfiniteBits
import Game.Levels.BasicExercises.L31_NoPowerBijection
import Game.Levels.BasicExercises.L32_RussellImpossible
import Game.Levels.BasicExercises.L33_IntAddExercise
import Game.Levels.BasicExercises.L34_IntMulExercise
import Game.Levels.BasicExercises.L35_NegInv
import Game.Levels.BasicExercises.L36_NegEquivBijective
import Game.Levels.BasicExercises.L37_NegPreservesAdd
import Game.Levels.BasicExercises.L38_NegAddIso
import Game.Levels.BasicExercises.L39_NegNotMonotone

World "BasicExercises"
Title "第28回　基本演習"
Introduction "
二つの入力を区別したいときと、すべての出力に届くかを知りたいとき、どの集合を選べばよいでしょうか。これまでに学んだ定義と定理の中から、次の一歩に使えるものを選んでみましょう。

前半では集合の等式から写像の性質を読み取ります。後半ではビット列を数え、対角線論法や整数の構成を振り返り、最後に同じ写像が加法と順序を保つかを比べます。入力例と違う証人や反例を選んでも証明できますが、その後のヒントが表示されないことがあります。
"
Conclusion "
### 一点集合と全体集合の使い分け

すべての `S, T` で `f '' (S ∩ T) = f '' S ∩ f '' T` が成り立つことは単射性と同値です。二つの入力だけを調べるには、それぞれの一点集合を使いました。すべての `T` で `f '' (f ⁻¹' T) = T` が成り立つことは全射性と同値です。こちらは終域の全体集合を選ぶと、すべての出力に一度に手が届きます。

### 番号から入力を読み取る

正の自然数とビットの組には、奇数と偶数を振り分けて全単射を作りました。有限列では空列に 0 を残し、正の符号の偶奇で先頭を区別しました。列の単射性を帰納法で示すときは、比較相手を任意にしておくと、先頭を外した後の短い列どうしにも帰納法の仮定を使えます。

### 長さの上限と列の終わり

長さに上限がなくても、各列に終わりがあれば有限ビット列全体は可算です。一方、無限ビット列全体は対角線論法で非可算と分かります。第31問でも、全射から漏れる対角集合を使って冪集合への全単射を排除しました。

### 場合分けと排中律

第19問は自然数の余りを計算して判定できます。第32問の `by_cases` では、一般の所属関係について自己所属が成り立つかを分けるために排中律を使いました。第22回第27問では同じ矛盾を同値の二方向だけから導きました。排中律を使ったのは今回選んだ証明です。

### 同じ写像で何を保てるか

整数を表す組は交差和で比べ、代表元が違っても同じ整数になりうることを確認しました。整数の符号反転は加法を保つ全単射ですが、大小は逆転します。次は[第29回「発展演習」](../advancedexercises)で、商集合を通る写像や、二本の二値列を一本にまとめる方法に取り組めます。
"
