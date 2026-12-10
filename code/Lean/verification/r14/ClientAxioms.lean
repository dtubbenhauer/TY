import Client

/-! Run from examples/FourierRecognitionClient, after its build, with
`lake env lean ../../verification/r14/ClientAxioms.lean`. -/
open FourierRecognitionClient
#print axioms r13_realizeFourierModel
#print axioms r13_classifyData
#print axioms opposite_normalizations
#print axioms characteristic_two
#print axioms unit_channel_obstruction
