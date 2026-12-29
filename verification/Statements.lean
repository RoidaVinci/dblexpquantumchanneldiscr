import Challenge

/-! Print all implicit parameters as well as the visible hypotheses.
The source of each statement is linked in `docs/Statements.md`. -/

open Quantum

/-! ## Paper statements -/

#check Paper.height_recursion
#check Paper.theorem1
#check Paper.theorem1_spans
#check Paper.theorem1_parallel
#check Paper.theorem1_sharp
#check Paper.one_call_power
#check Paper.error_sandwich
#check Paper.backward_rule
#check Paper.perfect_at_budget
#check Paper.cutoff_formula
#check Paper.theorem2
#check Paper.theorem2_infinite
#check Paper.theorem2_exponential
#check Paper.replacement
#check Paper.qutrit_transition
#check Paper.common_mass_jump
#check Paper.one_qubit
#check Paper.balanced_rate
#check Paper.phase_capacity
#check Paper.capacity_reversal
#check Paper.record_penalty
#check Paper.zero_evidence
#check Paper.restart_after_loss
#check Paper.final_sign_flip
#check Paper.two_call_errors
#check Paper.two_call_parallel
#check Paper.two_call_frontier
#check Paper.backup_at_eighty_percent
#check Paper.announced_loss
#check Paper.trial_predictions
#check Paper.fixed_schedule
#check Paper.batch_law

/-! ## Classification and the parallel bound -/

#check Physical.classification
#check Physical.sharp_rate
#check Physical.sandwich
#check Physical.risks_one
#check Physical.optimum_one
#check FilterPower.all_parallel
#check FilterPower.optimum_bound
#check Parallel.Measurement.family
#check Height.height_power
#check Choi.full_height

/-! ## Shareability and replacement noise -/

#check Capacity.Shareable.zero_capacity
#check Physical.Tree.integral
#check Physical.exact_max_all
#check Physical.perfect_iff_all
#check FixedSymmetric.exact_max_all
#check Hidden.binomial
#check Hidden.fixed
#check QutritDevice.curve_eq
#check QutritDevice.cutoff_interval
#check QutritDevice.cutoff_iff
#check QutritDevice.imperfect
#check QutritDevice.fixed_fast

/-! ## Detector, qutrit and finite optimum -/

#check Spin.row_mass
#check Spin.singlet
#check Spin.raw_to_letter
#check Spin.letter_to_raw
#check Spin.sign_distribution
#check Spin.Jump.positive
#check Spin.Jump.zero
#check Spin.Jump.discontinuous
#check Spin.Zstep
#check Spin.Zvalues
#check Spin.simple
#check Spin.square_bound
#check Spin.exact_coefficient
#check Spin.exact_optimum
#check Spin.one_qubit_optimum
#check Spin.physical_run
#check Spin.physical_lower
#check Spin.Device.recover
#check Spin.Play.implement
#check Spin.physical_optimal
#check Spin.physical_eq
#check Spin.Jump.full_eq
#check Spin.Jump.full_jump
#check Spin.Gates.columns
#check Spin.Gates.raw
#check Spin.Device.mark_norm
#check Spin.Device.place_norm
#check Spin.Device.decode_norm
#check Spin.Device.reversible
#check Spin.Device.with_continuation

/-! ## Physical ports and the surviving records -/

#check Spin.Circuit.gram
#check Spin.Circuit.defect_bound
#check Spin.Circuit.accumulated
#check Spin.Circuit.all_records
#check Spin.Circuit.symmetry
#check Spin.Circuit.Seen.external
#check Spin.Circuit.Seen.lost
#check Spin.Circuit.every_observer
#check Spin.Circuit.full_penalty
#check Spin.Circuit.near_erased
#check Spin.Spectral.formula
#check Spin.Spectral.helstrom
#check Spin.Spectral.classical_register
#check Spin.Spectral.retained_key
#check Spin.Raw.gram
#check Spin.Raw.implements
#check Spin.Raw.physical_minimum
#check Spin.Raw.joint_printout
#check Spin.Raw.order
#check Spin.Raw.trace_penalty
#check Spin.Raw.all_readings
#check Spin.Raw.trace_zero
#check Spin.Ports.matrix
#check Spin.Ports.average
#check Spin.Ports.equivalence
#check Spin.Ports.optimum
#check Spin.Ports.Plan.complete
#check Spin.Ports.Plan.correct
#check Spin.Ports.outside_eq
#check Spin.Ports.Observed.transfer
#check Spin.Ports.Observed.penalty
#check Spin.Ports.Observed.zero

/-! ## Sign loss, reversal and recovery -/

#check Spin.Circuit.loss_lower
#check Spin.Circuit.restart
#check Spin.Circuit.last_sign
#check Spin.Circuit.Last.swap
#check Spin.Circuit.Last.achieve
#check Spin.Circuit.Last.better
#check Spin.Circuit.sign_noise
#check Spin.Raw.Recover.bound
#check Spin.Raw.restart
#check Spin.Raw.Decodes.swap
#check Spin.Raw.sign_noise
#check Spin.Ports.Plan.restart
#check Spin.Ports.Plan.sign_noise

/-! ## The two-call experiment and Figure 2 -/

#check Spin.two_lower
#check Spin.two_upper
#check Spin.near
#check Spin.reduce_two
#check Spin.attain_two
#check Spin.frontier

/-! ## The general curve in B.5 and B.6 -/

#check Spin.Weighted.reduction
#check Spin.Weighted.attain
#check Spin.Weighted.frontier
#check Spin.Weighted.recovery
#check Spin.Weighted.simultaneous
#check Spin.Weighted.endpoint
#check Spin.Weighted.full_backup
#check Spin.Weighted.maximum
#check Spin.Weighted.optimum
#check Spin.Weighted.certificate_bound
#check Spin.Weighted.figure_two

/-! ## The balanced detector and its numerical bounds -/

#check Spin.Written.simultaneous
#check Spin.eighty_percent
#check Spin.one_in_nine
#check Spin.intactMean
#check Spin.unannounced
#check Spin.calibrated
#check Spin.trials
#check Spin.Record.measurement
#check Spin.Record.abstain
#check Spin.Record.classical_floor
#check Spin.Record.two_classical
#check Spin.ParallelTwo.floors
#check Spin.erased_bias
#check Spin.no_letter_needed
#check Spin.erasure_frontier
#check Spin.announced_one_in_nine
#check Spin.Endpoint.forced
#check Spin.Endpoint.witness
#check Spin.Endpoint.best
#check Spin.Angles.laboratory
#check Spin.Angles.optimized
#check Spin.Plot.sound
#check Spin.Plot.feasible_mix
#check Spin.Plot.endpoint
#check Spin.Plot.curve
#check Spin.Plot.interpolation

/-! ## Measurable classical records -/

#check Spin.Run.integrate
#check Spin.Cone.integrate
#check Spin.Raw.Measured.gram
#check Spin.Raw.Measured.cone
#check Spin.Raw.Measured.penalty
#check Spin.Raw.Measured.zero
#check Spin.RecordSpace.Density.keep
#check Spin.RecordSpace.Density.recover
#check Spin.RecordSpace.Density.event
#check Spin.RecordSpace.Density.overlap

/-! ## Dephasing and capacity -/

#check Spin.Record.dephasing_branch
#check Spin.Record.symmetric_pair
#check Spin.Phase.decomposition
#check Spin.Phase.law
#check Spin.Phase.Test.branch
#check Spin.Phase.Test.floor
#check Spin.Phase.reset_simulation
#check Spin.Phase.almost_one
#check Spin.Phase.repeatTest
#check Spin.Phase.exponential
#check Spin.Coding.classical_bound
#check Spin.Coding.total_score
#check Spin.Coding.concentration
#check Spin.Coding.code_upper
#check Spin.Coding.upper
#check Spin.Coding.performance
#check Spin.Coding.good_book
#check Spin.Coding.finite_code
#check Spin.Coding.achieve
#check Spin.Coding.phase_capacity
#check Spin.Coding.phase_channel
#check Spin.Coding.reset_matrix
#check Spin.Coding.simulate
#check Spin.Coding.padded_capacity
#check Spin.Coding.near_perfect
#check Spin.Phase.Measured.Tree.quadratic
#check Spin.Phase.Measured.Tree.floor
#check Spin.Phase.Measured.include_finite
#check Spin.Phase.Measured.exponential
#check Spin.Phase.Measured.capacity_reversal
#check Spin.Phase.Measured.Tree.classical
#check Spin.Phase.Measured.two_classical

/-! ## Batch schedules and error bounds -/

#check Spin.Batch.word_lower
#check Spin.Batch.word_upper
#check Spin.Batch.Block.propagate
#check Spin.Batch.Test.fixed
#check Spin.Batch.Test.abstention
#check Spin.Batch.construction
#check Spin.Batch.exact_schedule
#check Spin.Batch.abstention_schedule
#check Spin.Batch.parallel
#check Spin.Batch.recurrence
#check Spin.Batch.four_values
#check Spin.Batch.one_feedback
#check Spin.Batch.triangular
#check Spin.Batch.perturb_schedule
#check Spin.Batch.less_than_twice
#check Spin.Batch.Errors.comparison
#check Spin.Batch.guess_on_abstention
#check Spin.Batch.error_interval
#check Spin.Batch.uniform
#check Spin.Batch.moment_upper
#check Spin.Batch.moment_lower
#check Spin.Batch.telescope
#check Spin.Batch.best_schedule
#check Spin.Batch.best_abstention
#check Spin.Batch.batch_law

/-! ## Tensor inputs and the operational batch model -/

#check Spin.Batch.Tensor.signed_column
#check Spin.Batch.Tensor.mass_column
#check Spin.Batch.Tensor.block
#check Spin.Batch.Tensor.lower
#check Spin.Batch.Tensor.normalized_input
#check Spin.Batch.Tensor.output
#check Spin.Batch.Tensor.balance
#check Spin.Batch.Tensor.build
#check Spin.Batch.Tensor.optimum
#check Spin.Batch.Tensor.qubit
#check Spin.Batch.Tensor.compress
#check Spin.Batch.Tensor.increase
#check Spin.Batch.Tensor.printed_value
#check Spin.Batch.Tensor.all_inputs
#check Spin.Batch.Tensor.all_overlaps
#check Spin.Batch.Parallel.translate
#check Spin.Batch.Parallel.returned_gap
#check Spin.Batch.Parallel.returned_mono
#check Spin.Batch.Parallel.columns
#check Spin.Batch.Parallel.word_bound
#check Spin.Batch.Parallel.support
#check Spin.Batch.Lab.Reading.average
#check Spin.Batch.Lab.Reading.bound
#check Spin.Batch.Lab.optimal_read
#check Spin.Batch.integrate
#check Spin.Batch.Lab.Experiment.reduce
#check Spin.Batch.Lab.realize
#check Spin.Batch.Lab.exact
#check Spin.Batch.Lab.interval
#check Spin.Batch.Lab.fixed
#check Spin.Batch.Lab.batch_law
#check Spin.Batch.Tensor.product_entry
#check Spin.Batch.Tensor.unique_tag
#check Spin.Batch.Tensor.surviving
#check Spin.Batch.Tensor.unsupported
#check Spin.Batch.Tensor.laboratory
